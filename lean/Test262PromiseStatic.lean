import Test262PromiseStaticRead
import Test262PromiseStaticPost

/-!
A kernel certificate includes the full source, both script modes and all execution checks. The host fixes the no-includes synchronous harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseStatic
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.Success last

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (JsProof.Test262.script strict src) := by
  obtain ⟨last,done⟩ := f.check_iff.mp ok
  exact ⟨ts,f,last,lexedWith lexAll bind comment tokens strict,parsed,done⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.check = true := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  exact ⟨ts,f,lex,parsed,f.check_iff.mpr ⟨last,done⟩⟩

theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.Success last ∧ f.Post last := by
  obtain ⟨ts,f,last,lex,read,done⟩ := ok
  exact ⟨ts,f,last,lex,read,done,done.post⟩

def Diagnostic (strict : Bool) (effective : String) : Prop :=
  ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.diagnostic = true

theorem diagnose {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.diagnostic = true)
    (strict : Bool) : Diagnostic strict (JsProof.Test262.script strict src) :=
  ⟨ts,f,lexedWith lexAll bind comment tokens strict,parsed,ok⟩

theorem Diagnostic.evidence {strict : Bool} {effective : String} (ok : Diagnostic strict effective) :
    ∃ ts f s reason, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.Execution s ∧ Facts s f ∧ Notification s ∧ f.check = false ∧
      s.world.tasks.lookup 0 = some (.settled (.rejected reason)) := by
  obtain ⟨ts,f,lex,parsed,seen⟩ := ok
  obtain ⟨_,s,reason,run,notice,e⟩ := File.diagnostic_reason seen
  exact ⟨ts,f,s,reason,lex,parsed,run,run.facts,notice,File.separate seen,e⟩

end JsProof.Test262.PromiseStatic
