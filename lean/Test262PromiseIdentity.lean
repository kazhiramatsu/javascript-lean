import Test262PromiseIdentityRun
import Test262PromiseIdentityReadCustom

/-!
Complete pinned Scripts can have one of two separate certificate kinds. The diagnostic records the initially clean source checkpoint, the subsequent job invocation and the precise rejection excluding a normal success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseIdentity
def parse (ts : Tokens) : Option File :=
  Read.contexts ts <|> Read.identity ts <|> Read.custom ts

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts f out, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.Success out

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨last,done⟩ := f.check_iff.mp ok
  exact ⟨ts,f,last,lexedWith lexAll bind comment tokens strict,parsed,done⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.check = true := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  exact ⟨ts,f,lex,parsed,f.check_iff.mpr ⟨last,done⟩⟩

theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.run = some f.predicted ∧ f.asserted = true ∧ f.lateError = false := by
  obtain ⟨ts,f,lexed,parsed,success⟩ := ok.checked
  rw [f.gates.1,Bool.and_eq_true] at success
  refine ⟨_,_,lexed,parsed,File.run_iff.mpr ⟨success.1,rfl⟩,success.1,?_⟩
  cases eq : f.lateError
  · rfl
  · rw [eq] at success; cases success.2

def Diagnostic (strict : Bool) (effective : String) : Prop :=
  ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.diagnostic = true

theorem diagnose {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.diagnostic = true)
    (strict : Bool) : Diagnostic strict (script strict src) :=
  ⟨ts,f,lexedWith lexAll bind comment tokens strict,parsed,ok⟩

theorem Diagnostic.evidence {strict : Bool} {effective : String} (ok : Diagnostic strict effective) :
    ∃ ts f d id, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f = .identity (.replacement d) false ∧ d ≠ .undef ∧
      f.run = some (.identity (schedule d) (rejected d)) ∧
      (schedule d).heap.extra.ledger.unhandled = [] ∧
      (rejected d).heap.extra.trace = later ∧
      (rejected d).typeError = some id ∧
      (rejected d).heap.extra.ledger.lookup 1 = some (.settled (.rejected (.object id))) ∧
      (rejected d).heap.extra.ledger.queue = [] ∧
      (rejected d).heap.extra.ledger.unhandled = [1] ∧ f.check = false := by
  obtain ⟨ts,f,lexed,parsed,diag⟩ := ok
  obtain ⟨d,id,eq,bad,done,rest⟩ := File.diagnostic_reason diag
  exact ⟨ts,f,d,id,lexed,parsed,eq,bad,File.run_iff.mpr done,rest⟩

end JsProof.Test262.PromiseIdentity
