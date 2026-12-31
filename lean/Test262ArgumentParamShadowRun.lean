import Test262ArgumentParamShadowRead

/-! Only sloppy source is admitted. A lexical arrow has no own arguments binding and the function body has an independent var cell. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentParamShadow
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ParameterScope (Closure Region Chain parameters variables)

def check : Program → Bool
  | [] => true
  | b::bs => run argumentId b.commands (.object argumentId) && check bs

def Verified (p : Program) := ∀ b ∈ p, b.Pass

theorem verified {p} (ok : check p = true) : Verified p := by
  induction p with
  | nil => intro b mem;cases mem
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro block mem
    cases mem with
    | head => exact block_pass head
    | tail _ m => exact ih tail _ m

end JsProof.Test262.ArgumentParamShadow
