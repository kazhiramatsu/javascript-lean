import JSourceMutableDecision

/-! Concrete equivalence proofs and counterexamples from source text. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Typed

def Param.twin :=
  "export function run(x) { for (; x; x = false) { } " ++
  "for (; x; x = false) { continue; } return x; }"

def Param.constantFalse := "export function run(x) { x = false; return x; }"

theorem Param.duplicate (cfg : Concrete.Input) :
    Param.Correct cfg Param.example Param.twin .equivalent :=
  Param.correct cfg (by kernel_rfl)

theorem Param.constant_result (cfg : Concrete.Input) :
    Param.Correct cfg Param.mixed Param.constantFalse .equivalent :=
  Param.correct cfg (by kernel_rfl)

theorem Param.vs_constant (cfg : Concrete.Input) :
    Param.Correct cfg Param.example Param.constantFalse (.different []) :=
  Param.correct cfg (by kernel_rfl)

theorem Param.vs_identity (cfg : Concrete.Input) :
    Param.Correct cfg Param.example "export function run(x) { return x; }"
      (.different [Flow.flag true]) :=
  Param.correct cfg (by kernel_rfl)

theorem Param.no_guess :
    Param.compare Param.example "export function run(x) { return !x; }" = none := by
  kernel_rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.duplicate
#print axioms JsProof.JSCert.Source.Param.constant_result
#print axioms JsProof.JSCert.Source.Param.vs_constant
#print axioms JsProof.JSCert.Source.Param.vs_identity
#print axioms JsProof.JSCert.Source.Param.no_guess
