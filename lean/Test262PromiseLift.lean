import Test262PromiseLiftRead
import Test262PromiseLiftPost

/-!
Byte-exact Script certificates for both modes, separated by the availability of isConstructor.js. The checked execution recovers the order of all source assertions and exact terminal effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts f outs, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
    f.helper = helper ∧ f.Execution outs

theorem pass {src header body : String} {ts : Tokens} {f : File} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check helper = true)
    (strict : Bool) : Pass helper strict (JsProof.Test262.script strict src) := by
  obtain ⟨used,os,ran⟩ := (f.check_iff helper).mp ok
  exact ⟨ts,f,os,lexedWith lexAll bind comment tokens strict,parsed,used,ran⟩

theorem Pass.checked {helper strict : Bool} {effective : String} (h : Pass helper strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.check helper = true := by
  obtain ⟨ts,f,os,lex,parsed,used,ran⟩ := h
  exact ⟨ts,f,lex,parsed,(f.check_iff helper).mpr ⟨used,os,ran⟩⟩

theorem Pass.completed {helper strict : Bool} {effective : String} (h : Pass helper strict effective) :
    ∃ ts f outs, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.helper = helper ∧ f.Execution outs ∧ f.Post outs := by
  obtain ⟨ts,f,os,lex,parsed,used,ran⟩ := h
  exact ⟨ts,f,os,lex,parsed,used,ran,ran.post⟩

end JsProof.Test262.PromiseLift
