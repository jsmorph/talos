import Project.Xor.Program
import Project.ExactKernel
import Interpreter.Wasm.Host.Universal

/-!
# Specification for `xor`
-/

namespace Project.Xor.Spec

open Wasm

/-- The generated module imports standard I/O plus the allocator's terminal
OOM notification. -/
theorem module_imports : «module».imports = StdIO.imports ++ OOM.imports := rfl

/-- The universal host implements every operation required by the generated
module. -/
theorem universal_env_satisfies :
    (Universal.envFor «module»).Satisfies «module» (Universal.specFor «module») :=
  Universal.envFor_satisfies «module»

/-- Fuel-free relational execution of the exported byte-stream program. -/
def RunsBytes (input output : List UInt8) : Prop :=
  Universal.RunsBytes «module» "xor" input output

/-- Input and output under the universal host.

Informal spec:
With exactly two input bytes, the export terminates and its output
consists of their bitwise XOR. -/
@[spec_of "rust-exported" "xor::xor"]
def XorSpec : Prop :=
  ∀ first second : UInt8, RunsBytes [first, second] [first ^^^ second]

@[proves Project.Xor.Spec.XorSpec]
theorem proves : XorSpec := by
  intro first second
  refine ⟨_, rfl, SmallStep.runSteps_result_terminates (fuel := 121) ?_⟩
  have xor : [(second.toUInt32 ^^^ first.toUInt32).toUInt8] = [first ^^^ second] := by
    simp [UInt8.xor_comm]
  exact_kernel And.intro (Eq.refl ([] : List Value)) xor

#print axioms proves

end Project.Xor.Spec
