import Project.ByteEcho.Program
import Project.ExactKernel
import Interpreter.Wasm.Host.Universal

/-!
# Specification for `byte_echo`
-/

namespace Project.ByteEcho.Spec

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
  Universal.RunsBytes «module» "byte_echo" input output

/-- Input and output under the universal host.

Informal spec:
With exactly one input byte, the export terminates and its output
consists of the same byte. -/
@[spec_of "rust-exported" "byte_echo::byte_echo"]
def ByteEchoSpec : Prop :=
  ∀ byte : UInt8, RunsBytes [byte] [byte]

@[proves Project.ByteEcho.Spec.ByteEchoSpec]
theorem proves : ByteEchoSpec := by
  intro byte
  refine ⟨_, rfl, SmallStep.runSteps_result_terminates (fuel := 85) ?_⟩
  exact_kernel And.intro (Eq.refl ([] : List Value)) (Eq.refl [byte])

#print axioms proves

end Project.ByteEcho.Spec
