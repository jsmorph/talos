import Project.FloatMinmax.Model
import Project.FloatMinmax.Program
import CodeLib.IEEE32.Exec

/-!
# Execution of the two binary32 comparison exports

Each call proof takes a proof for the rest of the caller and prepends the
callee's steps.  Both scans use the same induction on the number of elements
remaining.  The loop head fixes only the index slot.  Its accumulator and
every subsequent element come from the current linear memory.
-/

namespace Project.FloatMinmax

open Wasm Wasm.SmallStep

def initial (m : Mem) : Store Unit :=
  { («module».initialStore : Store Unit) with mem := m }

def exportName : Direction → String
  | .min => "check_min"
  | .max => "check_max"

/-- Entry uses the module's globals and tables and the supplied linear
memory.  The caller provides the arguments in operand-stack order. -/
def Runs (d : Direction) (ptr len : UInt32) (m : Mem) (result : UInt32) (final : Mem) : Prop :=
  ∃ index c,
    «module».findExport (exportName d) = some index ∧
    initConfig { module := «module», host := {} } index (initial m) [.i32 len, .i32 ptr] =
      .ok c ∧
    TerminatesWith c (fun values store =>
      values = [.i32 result] ∧ store = { c.store with wasm := initial final })

namespace Proof

private def machine (sp : UInt32) (m : Mem) : MachineStore Unit :=
  setGlobal { runtime := { instances := #[{ module := «module», host := {} }], entry := ⟨0⟩ }
              wasm := initial m } 0 (.i32 sp)

private def running (sp : UInt32) (m : Mem) (params locals values : List Value)
    (code : Program) (controls : List ControlFrame) (calls : List CallFrame) : Config Unit :=
  ⟨.running ⟨⟨params, locals, values⟩, code, 1, [], controls, calls⟩, machine sp m⟩

/-- The two-argument call returns one value and restores the stack pointer.
The caller's continuation, control labels, and other operands are arbitrary. -/
private def Returns (id : Nat) (a b result : Value) (sp : UInt32) (m m' : Mem) : Prop :=
  ∀ params locals values code controls calls post,
    TerminatesWith (running sp m' params locals (result :: values) code controls calls) post →
    TerminatesWith (running sp m params locals (b :: a :: values)
      (.call id :: code) controls calls) post

local macro "step " rule:term : tactic => `(tactic| apply TerminatesWith.prepend $rule)

private theorem select_f32 (b : Bool) (a x : UInt32) :
    Value.f32 (if b then a else x) =
      if (if b then 1 else 0 : UInt32) ≠ 0 then .f32 a else .f32 x := by
  cases b <;> rfl

private def intrinsic : Direction → Nat
  | .min => 67
  | .max => 66

private def helper : Direction → Nat
  | .min => 3
  | .max => 1

local macro "enter_frame" : tactic =>
  `(tactic| (
    step (.globalGet rfl)
    step .const
    step .sub
    step (.localSet rfl)
    step (.localGet rfl)
    step (.globalSet rfl)))

local macro "restore_frame" : tactic =>
  `(tactic| (
    step (.localGet rfl)
    step .const
    step .add
    step (.globalSet rfl)))

private theorem intrinsic_returns (d : Direction) (a x : UInt32) (m : Mem) :
    Returns (intrinsic d) (.f32 a) (.f32 x) (.f32 (select d a x)) 1048528 m m := by
  intro ps ls vs code controls calls post tail
  cases d <;> (
    step (.call (Nat.not_lt_zero _) rfl)
    iterate 5 step (.localGet rfl)
    step (.scalarFloat2 rfl rfl rfl)
    step (.select (select_f32 _ _ _))
    iterate 2 step (.localGet rfl)
    step (.scalarFloat2 rfl rfl rfl)
    step (.select (select_f32 _ _ _))
    step (.returnFromCallFallthrough rfl)
    simp only [IEEE32Exec.f32Ne_self_iff_isNaN]
    exact tail)

private theorem helper_returns (d : Direction) (a x : UInt32) (m : Mem)
    (stack : 16 ≤ m.pages) :
    Returns (helper d) (.f32 a) (.f32 x) (.f32 (select d a x)) 1048544 m
      (m.write32 1048540 (select d a x)) := by
  have slot : 1048544 ≤ m.pages * 65536 := by omega
  have hop := intrinsic_returns d a x m
  intro ps ls vs code controls calls post tail
  cases d <;> (
    step (.call (Nat.not_lt_zero _) rfl)
    enter_frame
    iterate 3 step (.localGet rfl)
    apply hop
    step (.f32Store rfl slot)
    step (.localGet rfl)
    step (.f32Load rfl slot)
    erw [Mem.read32_write32_same m 1048540]
    step (.localSet rfl)
    restore_frame
    step (.localGet rfl)
    step (.returnFromCallExplicit rfl)
    exact tail)

private def passId (d : Direction) (k : Pass) : Nat :=
  match d, k with
  | .min, .naive => 5
  | .max, .naive => 4
  | .min, .optimized => 2
  | .max, .optimized => 0

private def loopOf (code : Program) : Option ControlFrame :=
  match code.drop 7 with
  | .loop p r body _ _ :: after => some ⟨.loop, p, r, body, after, []⟩
  | _ => none

private def frame (d : Direction) (k : Pass) : ControlFrame :=
  let code := («module».funcs[passId d k]'(by cases d <;> cases k <;> decide)).body
  (loopOf code).get (by cases d <;> cases k <;> rfl)

private def loopHead (d : Direction) (k : Pass) (ptr len : UInt32)
    (m : Mem) (u v : Value) (calls : List CallFrame) : Config Unit :=
  running 1048544 m [.i32 ptr, .i32 len] [.i32 1048544, .f32 0, u, v] []
    (frame d k).body [frame d k] calls

private def resumed (m : Mem) (caller : CallFrame) (calls : List CallFrame) : Config Unit :=
  let locals := { caller.locals with values := .f32 (m.read32 1048552) :: caller.locals.values }
  ⟨.running ⟨locals, caller.continuation, caller.resultArity, caller.callerRemainder,
    caller.control, calls⟩, machine 1048560 m⟩

private theorem load_word (v : UInt32)
    {store : MachineStore Unit} {base offset : UInt32} {ps ls vs code arity rest controls calls}
    (bound : base.toNat + offset.toNat + 4 ≤ store.wasm.mem.pages * 65536)
    (read : store.wasm.mem.read32 (base + offset) = v) :
    Step ⟨.running ⟨⟨ps, ls, .i32 base :: vs⟩,
          .load32 offset :: code, arity, rest, controls, calls⟩, store⟩
        (.instruction (.load32 offset))
        ⟨.running ⟨⟨ps, ls, .i32 v :: vs⟩, code, arity, rest, controls, calls⟩, store⟩ := by
  subst v
  exact .load32 bound

local macro "increment " i:term ", " bound:term ", " index:term : tactic =>
  `(tactic| (
    step (.localGet rfl)
    step (.localGet rfl)
    step (load_word $i (by exact $bound) (by exact $index))
    step .const
    step .add
    step (.store32 (by exact $bound))
    step (.br rfl)))

local macro "test_index " bound:term ", " index:term ", " test:term : tactic =>
  `(tactic| (
    step .block
    step (.localGet rfl)
    step (load_word _ (by exact $bound) (by exact $index))
    step (.localGet rfl)
    step (.ltU $test)
    step .const
    step .and))

local macro "guard_index " test:term : tactic =>
  `(tactic| (
    step (.localGet rfl)
    step (.localGet rfl)
    step (.ltU $test)
    step .const
    step .and
    step (.eqz rfl)
    step .brIfZero))

local macro "read_element " bound:term : tactic =>
  `(tactic| (
    step (.localGet rfl)
    step (.localGet rfl)
    step .const
    step .shl
    step .add
    step (.f32Load rfl (by exact $bound))
    erw [UInt32.add_zero]))

private theorem element_bound {m ptr len} (h : InBounds m ptr len) {i} (hi : i < len) :
    (address ptr i).toNat + 4 ≤ m.pages * 65536 := by
  rw [address_toNat hi h.fit]
  rw [UInt32.lt_iff_toNat_lt] at hi
  have := h.capacity
  omega

private theorem loop_done (d k ptr len m u v) (caller : CallFrame) (calls post)
    (hsame : caller.returningInstance = ⟨0⟩)
    (h : InBounds m ptr len) (index : m.read32 1048556 = len)
    (tail : TerminatesWith (resumed m caller calls) post) :
    TerminatesWith (loopHead d k ptr len m u v (caller :: calls)) post := by
  have pos := h.stack
  have counter : 1048560 ≤ m.pages * 65536 := by omega
  have acc : 1048556 ≤ m.pages * 65536 := by omega
  have stop : (0 : UInt32) = if len < len then 1 else 0 := by simp
  cases d <;> cases k <;> (
    test_index counter, index, stop
    step .brIfZero
    step (.localGet rfl)
    step (.f32Load rfl acc)
    step (.localSet rfl)
    restore_frame
    step (.localGet rfl)
    step (.returnFromCallExplicit (by exact hsame))
    exact tail)

private theorem optimized_next (d ptr len m u v calls post i)
    (h : InBounds m ptr len) (index : m.read32 1048556 = i) (hi : i < len)
    (tail : ∀ u' v', TerminatesWith (loopHead d .optimized ptr len
      ((update d .optimized m (m.read32 (address ptr i))).write32 1048556 (1 + i))
      u' v' calls) post) :
    TerminatesWith (loopHead d .optimized ptr len m u v calls) post := by
  have pos := h.stack
  have counter : 1048560 ≤ m.pages * 65536 := by omega
  have acc : 1048556 ≤ m.pages * 65536 := by omega
  have go : (1 : UInt32) = if i < len then 1 else 0 := by simp [hi]
  have call := helper_returns d (m.read32 1048552) (m.read32 (address ptr i)) m pos
  have next : (update d .optimized m (m.read32 (address ptr i))).read32 1048556 = i :=
    (update_index _ _ _ _).trans index
  cases d <;> (
    test_index counter, index, go
    step (.brIf (by decide) rfl)
    step (.localGet rfl)
    step (.f32Load rfl acc)
    step (.localSet rfl)
    step (.localGet rfl)
    step (load_word i (by exact counter) (by exact index))
    step (.localSet rfl)
    step .block
    guard_index go
    step (.localGet rfl)
    step (.localGet rfl)
    read_element (element_bound h hi)
    apply call
    step (.f32Store rfl acc)
    increment i, counter, next
    apply tail)

private theorem naive_next (d ptr len m u v calls post i)
    (h : InBounds m ptr len) (index : m.read32 1048556 = i) (hi : i < len)
    (tail : ∀ u' v', TerminatesWith (loopHead d .naive ptr len
      ((update d .naive m (m.read32 (address ptr i))).write32 1048556 (1 + i))
      u' v' calls) post) :
    TerminatesWith (loopHead d .naive ptr len m u v calls) post := by
  have pos := h.stack
  have counter : 1048560 ≤ m.pages * 65536 := by omega
  have acc : 1048556 ≤ m.pages * 65536 := by omega
  have go : (1 : UInt32) = if i < len then 1 else 0 := by simp [hi]
  have next : (update d .naive m (m.read32 (address ptr i))).read32 1048556 = i :=
    (update_index _ _ _ _).trans index
  simp only [update] at tail next
  generalize cmp : better d (m.read32 1048552) (m.read32 (address ptr i)) = b at tail next
  cases d <;> (
    test_index counter, index, go
    step (.brIf (by decide) rfl)
    step (.localGet rfl)
    step (load_word i (by exact counter) (by exact index))
    step (.localSet rfl)
    iterate 3 step .block
    guard_index go
    read_element (element_bound h hi)
    step (.localGet rfl)
    step (.f32Load rfl acc)
    step (.scalarFloat2 (value := .i32 (if b then 1 else 0)) rfl rfl
      (by rw [← cmp]; rfl))
    step .const
    step .and
    cases b
    case' false =>
      step .brIfZero
      step (.br rfl)
    case' true =>
      step (.brIf (by decide) rfl)
      step (.localGet rfl)
      step (load_word i (by exact counter) (by exact index))
      step (.localSet rfl)
      step .block
      guard_index go
      step (.localGet rfl)
      read_element (element_bound h hi)
      step (.f32Store rfl acc)
      step (.br rfl))
  all_goals
    increment i, counter, next
    apply tail

private theorem same_bounds {ptr len m m'} (h : InBounds m ptr len)
    (pages : m'.pages = m.pages) : InBounds m' ptr len := by
  exact ⟨h.nonempty, pages.symm ▸ h.stack, h.fit, by rw [pages]; exact h.capacity⟩

private theorem run_loop (d k ptr len m u v) (caller : CallFrame) (calls post n i)
    (hsame : caller.returningInstance = ⟨0⟩)
    (h : InBounds m ptr len) (index : m.read32 1048556 = i)
    (count : i.toNat + n = len.toNat)
    (tail : TerminatesWith (resumed (scan d k ptr n i m) caller calls) post) :
    TerminatesWith (loopHead d k ptr len m u v (caller :: calls)) post := by
  induction n generalizing i m u v with
  | zero =>
    have last : i = len := UInt32.toNat_inj.mp count
    exact loop_done d k ptr len m u v caller calls post hsame h (index.trans last) tail
  | succ n ih =>
    have hi : i < len := UInt32.lt_iff_toNat_lt.mpr (by omega)
    let next := (update d k m (m.read32 (address ptr i))).write32 1048556 (1 + i)
    have cont (u' v') : TerminatesWith (loopHead d k ptr len next u' v' (caller :: calls)) post :=
      ih next u' v' (1 + i) (same_bounds h (by simp [next])) (Mem.read32_write32_same _ _ _)
        (by rw [next_toNat hi]; omega) tail
    cases k
    · exact naive_next _ _ _ _ _ _ _ _ _ h index hi cont
    · exact optimized_next _ _ _ _ _ _ _ _ _ h index hi cont

private theorem pass_returns (d k ptr len m) (h : InBounds m ptr len) :
    Returns (passId d k) (.i32 ptr) (.i32 len)
      (.f32 ((runPass d k ptr len m).read32 1048552)) 1048560 m (runPass d k ptr len m) := by
  intro ps ls vs code controls calls post tail
  let caller : CallFrame := ⟨⟨ps, ls, vs⟩, code, 1, [], controls, ⟨0⟩⟩
  have positive := UInt32.lt_iff_toNat_lt.mp h.nonempty
  have iter (u v) :
      TerminatesWith (loopHead d k ptr len (start m ptr) u v (caller :: calls)) post :=
    run_loop d k ptr len (start m ptr) u v caller calls post (len.toNat - 1) 1 rfl
      (same_bounds h rfl) (Mem.read32_write32_same _ _ _)
      (by rw [UInt32.toNat_one]; omega) tail
  have pos := h.stack
  have cap := h.capacity
  have counter : 1048560 ≤ m.pages * 65536 := by omega
  have acc : 1048556 ≤ m.pages * 65536 := by omega
  have first : ptr.toNat + 4 ≤ m.pages * 65536 := by omega
  have go : (1 : UInt32) = if 0 < len then 1 else 0 := by simp [h.nonempty]
  cases d <;> cases k <;> (
    step (.call (Nat.not_lt_zero _) rfl)
    enter_frame
    step .block
    step .block
    step .const
    step (.localGet rfl)
    step (.ltU go)
    step .const
    step .and
    step (.eqz rfl)
    step .brIfZero
    step (.localGet rfl)
    step (.localGet rfl)
    step (.f32Load rfl first)
    erw [UInt32.add_zero]
    step (.f32Store rfl acc)
    step (.localGet rfl)
    step .const
    step (.store32 (by exact counter))
    step (.br rfl)
    step .loop
    apply iter)

private def entry : Direction → Nat
  | .max => 7
  | .min => 8

private def config (d : Direction) (ptr len : UInt32) (m : Mem) : Config Unit :=
  running 1048576 m [.i32 ptr, .i32 len] [.i32 0, .i32 0, .i32 0, .i32 0] []
    («module».funcs[entry d]'(by cases d <;> decide)).body [] []

private theorem execute (d ptr len m) (h : InBounds m ptr len) :
    TerminatesWith (config d ptr len m) (fun values store =>
      values = [.i32 (check d ptr len m).1] ∧ store = machine 1048576 (check d ptr len m).2) := by
  let s := slice m ptr len
  let a := runPass d .naive ptr len s
  let b := runPass d .optimized ptr len a
  have hs : InBounds s ptr len := same_bounds h rfl
  have ha : InBounds a ptr len := same_bounds hs (runPass_pages _ _ _ _ _)
  have hb : InBounds b ptr len := same_bounds ha (runPass_pages _ _ _ _ _)
  have first := pass_returns d .naive ptr len s hs
  have second := pass_returns d .optimized ptr len a ha
  have headroom := h.stack
  have ptrSlot : 1048564 ≤ m.pages * 65536 := by omega
  have lenSlot : 1048568 ≤ m.pages * 65536 := by omega
  have resultSlot : 1048576 ≤ b.pages * 65536 := by have := hb.stack; omega
  have ptrRead : s.read32 1048560 = ptr := Mem.read32_write32_same _ _ _
  have lenRead : s.read32 1048564 = len := by
    unfold s slice
    rw [Mem.read32_write32_disjoint _ _ _ _ (by decide), Mem.read32_write32_same]
  change TerminatesWith _ (fun values store =>
    values = [.i32 (flag (a.read32 1048552) (b.read32 1048552))] ∧
    store = machine 1048576 (b.write32 1048572 (flag (a.read32 1048552) (b.read32 1048552))))
  unfold flag
  generalize test : IEEE32.eq (a.read32 1048552) (b.read32 1048552) = yes
  cases d <;> (
    enter_frame
    iterate 3 step (.localGet rfl)
    step .const
    step (.call (Nat.not_lt_zero _) rfl)
    iterate 2 step (.localGet rfl)
    step (.store32 (by exact lenSlot))
    iterate 2 step (.localGet rfl)
    step (.store32 (by exact ptrSlot))
    step (.returnFromCallExplicit rfl)
    step (.localGet rfl)
    step (load_word len (by exact lenSlot) (by exact lenRead))
    step (.localSet rfl)
    step (.localGet rfl)
    step (load_word ptr (by exact ptrSlot) (by exact ptrRead))
    step (.localSet rfl)
    iterate 2 step .block
    iterate 2 step (.localGet rfl)
    apply first
    iterate 2 step (.localGet rfl)
    apply second
    step (.scalarFloat2 (value := .i32 (if yes then 1 else 0)) rfl rfl
      (by rw [← test]; rfl))
    step .const
    step .and
    cases yes
    case' false =>
      step .brIfZero
      step (.localGet rfl)
      step .const
      step (.store32 (by exact resultSlot))
      step (.br rfl)
      step (.localGet rfl)
      step (load_word 0 (by exact resultSlot) (by exact Mem.read32_write32_same b 1048572 0))
    case' true =>
      step (.brIf (by decide) rfl)
      step (.localGet rfl)
      step .const
      step (.store32 (by exact resultSlot))
      step (.exitControl rfl)
      step (.localGet rfl)
      step (load_word 1 (by exact resultSlot) (by exact Mem.read32_write32_same b 1048572 1)))
  all_goals
    step (.localSet rfl)
    restore_frame
    step (.localGet rfl)
    step .returnFromFunction
    apply TerminatesWith.done
    exact ⟨rfl, rfl⟩

theorem exported (d ptr len m) (h : InBounds m ptr len) :
    Runs d ptr len m (check d ptr len m).1 (check d ptr len m).2 := by
  refine ⟨entry d, config d ptr len m, ?_, ?_, ?_⟩
  · cases d <;> rfl
  · cases d <;> rfl
  · exact execute d ptr len m h

end Proof

end Project.FloatMinmax
