import Test262PromiseBarrierRead
import Test262PromiseBarrierLaws

/-!
The supplied harness mode must match exactly. Every certificate covers the original bytes, an allowed trivia prefix, the effective script, the complete token stream and a deterministic execution with a concrete post-state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
def parse := Read.program

def Pass (helper : Helpers) (strict : Bool) (effective : String) : Prop :=
  ∃ ts f out, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.Execution helper out

theorem pass {src header body : String} {ts : Tokens} {f : File} {helper : Helpers}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check helper = true)
    (strict : Bool) : Pass helper strict (JsProof.Test262.script strict src) := by
  obtain ⟨result,done⟩ := (f.check_iff helper).mp ok
  exact ⟨ts,f,result,lexedWith lexAll bind comment tokens strict,parsed,done⟩

theorem Pass.checked {helper : Helpers} {strict : Bool} {effective : String}
    (ok : Pass helper strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.check helper = true := by
  obtain ⟨ts,f,out,lex,parsed,done⟩ := ok
  exact ⟨ts,f,lex,parsed,(f.check_iff helper).mpr ⟨out,done⟩⟩

theorem Pass.completed {helper : Helpers} {strict : Bool} {effective : String}
    (ok : Pass helper strict effective) :
    ∃ ts f out, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.Execution helper out ∧ f.Post helper out := by
  obtain ⟨ts,f,out,lex,read,done⟩ := ok
  exact ⟨ts,f,out,lex,read,done,done.post⟩

end JsProof.Test262.PromiseBarrier
