import Test262AsyncPromiseReactionHelper
import Test262AsyncPromiseReactionAbrupt

/-!
The selected source profile fixes the helper list. The required modes come from the source flags and harness. All required modes execute with ordinary call semantics in their own Script realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse helpers ts = some p ∧ Success strict p t

theorem pass {src header body : String} {helpers : Bool} {ts : Tokens} {p : Program}
    {required : Modes}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse helpers ts = some p)
    (ok : check required p = true) (strict : Bool) (mode : required.includes strict = true) :
    Pass helpers strict (script strict src) := by
  obtain ⟨last,success⟩ := check_iff.mp ok strict mode
  exact ⟨ts,p,last,lexedWith lexAll bind comment tokens strict,parsed,success⟩

theorem Pass.checked {helpers strict : Bool} {effective : String} (ok : Pass helpers strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse helpers ts = some p ∧
      p.verify strict = true := by
  obtain ⟨ts,p,last,lex,parsed,success⟩ := ok
  exact ⟨ts,p,lex,parsed,verify_iff.mpr ⟨last,success⟩⟩

theorem Pass.completed {helpers strict : Bool} {effective : String} (ok : Pass helpers strict effective) :
    ∃ ts p last, LexedWith lexAll strict effective ts ∧ parse helpers ts = some p ∧
      p.helper = helpers ∧ Success strict p last ∧ Post strict p last := by
  obtain ⟨ts,p,last,lex,parsed,success⟩ := ok
  exact ⟨ts,p,last,lex,parsed,(parse_iff.mp parsed).2,success,success.post⟩

end JsProof.Test262.AsyncPromiseReaction
