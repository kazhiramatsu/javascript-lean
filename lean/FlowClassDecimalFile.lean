import FlowClassComputedFile
import Test262ComputedDecimal

/-!
Retain the token-level decimal certificate, including the exact key
position and Fixed.Denotes for every conversion. The lowered program
then runs on the same machine as the plain computed-key profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.DecimalFlow

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts tokens p, LexedWith DecimalKeys.lexAll strict effective ts ∧
    ts.any DecimalKeys.Token.isDecimal = true ∧ DecimalKeys.Compiled [] ts tokens ∧
    WithComputed.parse tokens = some p ∧ p.statements ≠ [] ∧ ComputedFlow.Success p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ DecimalKeys.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,lex,decimal,lower,parsed,live,ok⟩
    exact ⟨_,_,_,lex,decimal,lower,parsed,live,ComputedFlow.success_iff.mp ok⟩
  · rintro ⟨_,_,_,lex,decimal,lower,parsed,live,ok⟩
    exact ⟨_,_,_,lex,decimal,lower,parsed,live,ComputedFlow.success_iff.mpr ok⟩

end JsProof.Test262.Classes.DecimalFlow
