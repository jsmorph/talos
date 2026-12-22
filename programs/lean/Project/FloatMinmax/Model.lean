import CodeLib.RustStd.Frame

/-!
# The two binary32 scans in `check_min` and `check_max`

The input may start at any byte.  The model threads linear memory through
the two scans because a store to a stack slot can change a later input word.
-/

namespace Project.FloatMinmax

open Wasm

inductive Direction where
  | min | max

inductive Pass where
  | naive | optimized

structure InBounds (m : Mem) (ptr len : UInt32) : Prop where
  nonempty : 0 < len
  stack : 16 ≤ m.pages
  fit : ptr.toNat + 4 * len.toNat ≤ UInt32.size
  capacity : ptr.toNat + 4 * len.toNat ≤ m.pages * 65536

/-- The array avoids the helper's spill and the four consecutive words
holding the accumulator, index, pointer, and length.  The result store at
1048572 follows the last input read. -/
def Separate (ptr len : UInt32) : Prop :=
  (ptr.toNat + 4 * len.toNat ≤ 1048540 ∨ 1048544 ≤ ptr.toNat) ∧
  (ptr.toNat + 4 * len.toNat ≤ 1048552 ∨ 1048568 ≤ ptr.toNat)

def better (d : Direction) (a x : UInt32) : Bool :=
  match d with
  | .min => IEEE32.lt x a
  | .max => IEEE32.lt a x

/-- Selection by the two compiled helpers.  An ordered tie selects the
second operand for min and the first for max, including at signed zero. -/
def select (d : Direction) (a x : UInt32) : UInt32 :=
  match d with
  | .min => if IEEE32.isNaN x then a else if IEEE32.lt a x then a else x
  | .max => if IEEE32.isNaN a then x else if IEEE32.lt a x then x else a

def address (ptr i : UInt32) : UInt32 := (i <<< 2) + ptr

def slice (m : Mem) (ptr len : UInt32) : Mem :=
  (m.write32 1048564 len).write32 1048560 ptr

def start (m : Mem) (ptr : UInt32) : Mem :=
  (m.write32 1048552 (m.read32 ptr)).write32 1048556 1

def update (d : Direction) (k : Pass) (m : Mem) (x : UInt32) : Mem :=
  let a := m.read32 1048552
  match k with
  | .naive => if better d a x then m.write32 1048552 x else m
  | .optimized =>
    let y := select d a x
    (m.write32 1048540 y).write32 1048552 y

def scan (d : Direction) (k : Pass) (ptr : UInt32) : Nat → UInt32 → Mem → Mem
  | 0, _, m => m
  | n + 1, i, m =>
    let next := update d k m (m.read32 (address ptr i))
    scan d k ptr n (1 + i) (next.write32 1048556 (1 + i))

def runPass (d : Direction) (k : Pass) (ptr len : UInt32) (m : Mem) : Mem :=
  scan d k ptr (len.toNat - 1) 1 (start m ptr)

def flag (a b : UInt32) : UInt32 := if IEEE32.eq a b then 1 else 0

/-- The returned word and the final memory, including the result slot. -/
def check (d : Direction) (ptr len : UInt32) (m : Mem) : UInt32 × Mem :=
  let a := runPass d .naive ptr len (slice m ptr len)
  let b := runPass d .optimized ptr len a
  let f := flag (a.read32 1048552) (b.read32 1048552)
  (f, b.write32 1048572 f)

theorem address_toNat {ptr i len : UInt32} (hi : i < len)
    (fit : ptr.toNat + 4 * len.toNat ≤ UInt32.size) :
    (address ptr i).toNat = ptr.toNat + 4 * i.toNat := by
  rw [UInt32.lt_iff_toNat_lt] at hi
  rw [address, UInt32.toNat_add, UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
  change ((i.toNat * 4) % 4294967296 + ptr.toNat) % 4294967296 = _
  change _ ≤ 4294967296 at fit
  rw [Nat.mod_eq_of_lt (show i.toNat * 4 < 4294967296 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem next_toNat {i len : UInt32} (hi : i < len) : (1 + i).toNat = i.toNat + 1 := by
  have h : len.toNat < 4294967296 := len.toNat_lt_size
  rw [UInt32.lt_iff_toNat_lt] at hi
  rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega), Nat.add_comm]

@[simp] theorem update_pages (d k m x) : (update d k m x).pages = m.pages := by
  cases k <;> simp [update]
  split <;> rfl

@[simp] theorem scan_pages (d k ptr n i m) : (scan d k ptr n i m).pages = m.pages := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih => simp only [scan, ih, Mem.write32_pages, update_pages]

@[simp] theorem runPass_pages (d k ptr len m) : (runPass d k ptr len m).pages = m.pages := by
  simp [runPass, start]

private def Outside (q : UInt32) : Prop :=
  (q.toNat + 4 ≤ 1048540 ∨ 1048544 ≤ q.toNat) ∧
  (q.toNat + 4 ≤ 1048552 ∨ 1048568 ≤ q.toNat)

private theorem outside {ptr len i : UInt32} (sep : Separate ptr len)
    (fit : ptr.toNat + 4 * len.toNat ≤ UInt32.size) (hi : i < len) :
    Outside (address ptr i) := by
  rw [Outside, address_toNat hi fit]
  rw [UInt32.lt_iff_toNat_lt] at hi
  unfold Separate at sep
  omega

private theorem read_update (d k m x) {q : UInt32}
    (spill : q.toNat + 4 ≤ 1048540 ∨ 1048544 ≤ q.toNat)
    (acc : q.toNat + 4 ≤ 1048552 ∨ 1048556 ≤ q.toNat) :
    (update d k m x).read32 q = m.read32 q := by
  cases k <;> simp only [update]
  · split
    · exact Mem.read32_write32_disjoint _ _ _ _ acc
    · rfl
  · rw [Mem.read32_write32_disjoint _ _ _ _ acc, Mem.read32_write32_disjoint _ _ _ _ spill]

theorem update_index (d k m x) :
    (update d k m x).read32 1048556 = m.read32 1048556 :=
  read_update _ _ _ _ (by decide) (by decide)

private theorem read_next (d k m x i) {q} (h : Outside q) :
    ((update d k m x).write32 1048556 i).read32 q = m.read32 q := by
  unfold Outside at h
  rw [Mem.read32_write32_disjoint _ _ _ _ (by simp; omega), read_update _ _ _ _ h.1 (by omega)]

private theorem read_start (m ptr) {q} (h : Outside q) :
    (start m ptr).read32 q = m.read32 q := by
  unfold Outside at h
  rw [start, Mem.read32_write32_disjoint _ _ _ _ (by simp; omega),
    Mem.read32_write32_disjoint _ _ _ _ (by simp; omega)]

private theorem read_pass (d k ptr len m) {q} (h : Outside q) :
    (runPass d k ptr len m).read32 q = m.read32 q := by
  have keep (n i m) : (scan d k ptr n i m).read32 q = m.read32 q := by
    induction n generalizing i m with
    | zero => rfl
    | succ n ih => rw [scan, ih, read_next _ _ _ _ _ h]
  rw [runPass, keep, read_start _ _ h]

private theorem read_slice (m ptr len) {q} (h : Outside q) :
    (slice m ptr len).read32 q = m.read32 q := by
  unfold Outside at h
  rw [slice, Mem.read32_write32_disjoint _ _ _ _ (by simp; omega),
    Mem.read32_write32_disjoint _ _ _ _ (by simp; omega)]

def combine (d : Direction) (k : Pass) (a x : UInt32) : UInt32 :=
  match k with
  | .naive => if better d a x then x else a
  | .optimized => select d a x

/-- The scan over an immutable input, starting at index `i` with accumulator `a`. -/
def fold (d : Direction) (k : Pass) (ptr : UInt32) (src : Mem) :
    Nat → UInt32 → UInt32 → UInt32
  | 0, _, a => a
  | n + 1, i, a =>
    fold d k ptr src n (1 + i) (combine d k a (src.read32 (address ptr i)))

private theorem read_acc (d k m x i) :
    ((update d k m x).write32 1048556 i).read32 1048552 =
      combine d k (m.read32 1048552) x := by
  rw [Mem.read32_write32_disjoint _ _ _ _ (by decide)]
  cases k <;> simp [update, combine]
  split <;> simp

private theorem pass_eq_fold (d k) {ptr len src} (h : InBounds src ptr len)
    (sep : Separate ptr len) (m : Mem)
    (agree : ∀ q, Outside q → m.read32 q = src.read32 q) :
    (runPass d k ptr len m).read32 1048552 =
      fold d k ptr src (len.toNat - 1) 1 (src.read32 ptr) := by
  have loop (n : Nat) (i : UInt32) (s : Mem) (count : i.toNat + n = len.toNat)
      (same : ∀ q, Outside q → s.read32 q = src.read32 q) :
      (scan d k ptr n i s).read32 1048552 =
        fold d k ptr src n i (s.read32 1048552) := by
    induction n generalizing i s with
    | zero => rfl
    | succ n ih =>
      have hi : i < len := UInt32.lt_iff_toNat_lt.mpr (by omega)
      rw [scan, fold, ih _ _ (by rw [next_toNat hi]; omega)
        (fun q hq => (read_next _ _ _ _ _ hq).trans (same q hq)),
        read_acc, same _ (outside sep h.fit hi)]
  have pos := UInt32.lt_iff_toNat_lt.mp h.nonempty
  have hp : Outside ptr := by simpa [address] using outside sep h.fit h.nonempty
  have init (q) (hq : Outside q) : (start m ptr).read32 q = src.read32 q :=
    (read_start _ _ hq).trans (agree q hq)
  rw [runPass, loop _ _ _ (by rw [UInt32.toNat_one]; omega) init, start,
    Mem.read32_write32_disjoint _ _ _ _ (by decide), Mem.read32_write32_same, agree _ hp]

private theorem naive_nan (d a x) :
    IEEE32.isNaN (combine d .naive a x) = IEEE32.isNaN a := by
  cases d <;> cases hx : IEEE32.isNaN x <;> cases ha : IEEE32.isNaN a <;>
    simp [combine, better, IEEE32.lt, hx, ha]
  all_goals split <;> assumption

private theorem combine_eq (d a b x) (h : IEEE32.eq a b = true) :
    IEEE32.eq (combine d .naive a x) (combine d .optimized b x) = true := by
  simp [IEEE32.eq] at h
  obtain ⟨⟨ha, hb⟩, hab⟩ := h
  cases d <;> cases hx : IEEE32.isNaN x <;>
    simp [combine, better, select, IEEE32.lt, IEEE32.eq, ha, hb, hx, hab]
  all_goals split_ifs <;> simp [ha, hb, hx] <;> omega

private theorem fold_flag (d ptr src n i a b) (h : IEEE32.isNaN a = false → IEEE32.eq a b = true) :
    flag (fold d .naive ptr src n i a) (fold d .optimized ptr src n i b) =
      if IEEE32.isNaN a then 0 else 1 := by
  induction n generalizing i a b with
  | zero =>
    cases ha : IEEE32.isNaN a
    · simp [fold, flag, h ha]
    · simp [fold, flag, IEEE32.eq, ha]
  | succ n ih =>
    rw [fold, fold, ih, naive_nan]
    rw [naive_nan]
    exact fun ha => combine_eq _ _ _ _ (h ha)

/-- With separate storage the two accumulators are bit for bit the folds
of the corresponding selection rules over the original memory. -/
theorem separate_scans (d) {ptr len m} (h : InBounds m ptr len) (sep : Separate ptr len) :
    let a := runPass d .naive ptr len (slice m ptr len)
    let b := runPass d .optimized ptr len a
    a.read32 1048552 = fold d .naive ptr m (len.toNat - 1) 1 (m.read32 ptr) ∧
    b.read32 1048552 = fold d .optimized ptr m (len.toNat - 1) 1 (m.read32 ptr) := by
  let s := slice m ptr len
  have hs (q) (hq : Outside q) : s.read32 q = m.read32 q := read_slice _ _ _ hq
  have ht (q) (hq : Outside q) :
      (runPass d .naive ptr len s).read32 q = m.read32 q :=
    (read_pass _ _ _ _ _ hq).trans (hs q hq)
  exact ⟨pass_eq_fold d .naive h sep s hs, pass_eq_fold d .optimized h sep _ ht⟩

/-- For an immutable input both scans agree in IEEE equality unless the
first element is NaN.  Later NaNs leave a non-NaN accumulator unchanged. -/
theorem check_separate (d) {ptr len m} (h : InBounds m ptr len) (sep : Separate ptr len) :
    (check d ptr len m).1 = if IEEE32.isNaN (m.read32 ptr) then 0 else 1 := by
  obtain ⟨ha, hb⟩ := separate_scans d h sep
  simp only [check, ha, hb]
  exact fold_flag _ _ _ _ _ _ _ (by intro hn; simp [IEEE32.eq, hn])

end Project.FloatMinmax
