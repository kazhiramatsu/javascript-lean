import Test262AsyncGeneratorBrandParse
import Test262AsyncGeneratorBrandEvidence

/-!
Pristine intrinsics, fixed function bindings and no script-supplied effects other than the error handlers. Both strict modes share the receiver validation and exact intended arguments. Function.prototype.call passes the argument directly to a built-in.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {header body source : String} {ts : Tokens} {p : Program}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict source) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,p.check_iff.mp ok⟩

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ ∃ ts p, LexedWith lexAll strict effective ts ∧
      parse ts = some p ∧ p.check = true := by
  constructor
  · rintro ⟨ts,p,lexed,read,ok⟩
    exact ⟨ts,p,lexed,read,p.check_iff.mpr ok⟩
  · rintro ⟨ts,p,lexed,read,ok⟩
    exact ⟨ts,p,lexed,read,p.check_iff.mp ok⟩

theorem Pass.evidence {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p s js t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      Evidence p s js t := by
  obtain ⟨ts,p,lexed,read,success⟩ := ok
  obtain ⟨s,js,t,proof⟩ := Program.evidence success
  exact ⟨ts,p,s,js,t,lexed,read,proof⟩

end JsProof.Test262.AsyncGeneratorBrand
