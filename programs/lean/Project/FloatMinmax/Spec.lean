import Project.FloatMinmax.Proof

/-!
# Specification for `float_minmax`
-/

namespace Project.FloatMinmax.Spec

open Wasm

/-- Both Wasm exports compare a naive scan with a scan using the compiled
min or max helper.  The `check` function specifies the flag and the final
memory in load and store order, including unaligned and overlapping reads.

Informal spec:
On a nonempty array in bounds, with the module's stack mapped, the export
terminates.  It returns one exactly when the two results compare equal in
binary32.  If the input excludes the stack words written before the last
read, it returns zero exactly when the first element is NaN.  Later NaNs
and ties between signed zeros preserve that result. -/
@[spec_of "rust-exported" "float_minmax::check_min",
  spec_of "rust-exported" "float_minmax::check_max"]
def FloatMinmaxSpec : Prop :=
  ∀ (d : Direction) (ptr len : UInt32) (m : Mem), InBounds m ptr len →
    Runs d ptr len m (check d ptr len m).1 (check d ptr len m).2 ∧
    (Separate ptr len →
      Runs d ptr len m (if IEEE32.isNaN (m.read32 ptr) then 0 else 1) (check d ptr len m).2)

@[proves Project.FloatMinmax.Spec.FloatMinmaxSpec]
theorem proves : FloatMinmaxSpec := by
  intro d ptr len m h
  have run := Proof.exported d ptr len m h
  refine ⟨run, fun sep => ?_⟩
  rw [check_separate d h sep] at run
  exact run

/-- The first word aliases the index.  The naive minimum starts at +0
and leaves 2 in the index slot.  The optimized minimum starts at the
subnormal with bits 2, so the two results compare unequal. -/
theorem overlapping_index :
    Runs .min 1048556 2 (Mem.empty 17) 0 (check .min 1048556 2 (Mem.empty 17)).2 := by
  have bound : InBounds (Mem.empty 17) 1048556 2 := by constructor <;> decide
  have run := (proves .min _ _ _ bound).1
  rw [show (check .min 1048556 2 (Mem.empty 17)).1 = 0 by decide +kernel] at run
  exact run

#print axioms separate_scans
#print axioms proves
#print axioms overlapping_index

end Project.FloatMinmax.Spec
