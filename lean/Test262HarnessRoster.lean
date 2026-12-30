import Test262HarnessRosterRead

/-!
The roster assertion follows from identity of intrinsic constructor objects. All feature combinations use the same helper ordering and total-count proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessRoster
open Objects TypedArrays
open TypedArrayFamily (Family Features Factory address projection)
open TypedArrayBrands (abstractId)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

structure Runs (p : Program) : Prop where
  intrinsic : ∀ e, ∃ o, (projection e .constructor (.named "name")).node (address .constructor e) = some o ∧
    o.prototype = some abstractId ∧ TypedArrayInstances.initial.callable (.object abstractId) = true
  sameRoster : ∀ half, expected half p = (numeric half).map some
  distinct : ∀ a b : Element, a.name = b.name ↔ address .constructor a = address .constructor b
  observed : ∀ half features, Distribution half features

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,compare,compare,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨without,withHalf⟩
    refine ⟨shared,?_,fun a b => (byName a b).trans (byReference a b).symm,distribution⟩
    intro half; cases half <;> assumption
  · exact fun ok => ⟨ok.sameRoster false,ok.sameRoster true⟩
def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.HarnessRoster
