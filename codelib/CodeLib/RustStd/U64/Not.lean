module

public import CodeLib.RustStd.U64.Basic

@[expose] public section

/-! Rust compiles `!a` on a `u64` to an exclusive or with all bits set. -/

namespace Wasm.RustStd.U64
open Wasm Wasm.RustStd
open Iris Iris.ProgramLogic Language.Notation

abbrev MAX_U64 : UInt64 := 0xFFFF_FFFF_FFFF_FFFF

theorem xor_max_u64 (a : UInt64) : a ^^^ MAX_U64 = ~~~a :=
  UInt64.xor_neg_one

theorem not_chunk : UnChunk (T := UInt64) [.constI64 MAX_U64, .xorI64] (~~~ ·) := by
  intro α hlc inst s E Φ params localValues rest arity remainder
    controls calls a vs
  simp only [toV_u64, List.cons_append, List.nil_append]
  iintro Hwp
  iapply Wasm.SmallStep.wp_constI64
  inext
  iapply Wasm.SmallStep.wp_xorI64
  rw [xor_max_u64]
  inext
  iexact Hwp

end Wasm.RustStd.U64
