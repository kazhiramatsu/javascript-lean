import Test262PromiseTailOrder
import Test262PromiseTailReadJobs

/-!
A synchronous success and both unhandled-rejection diagnostics have disjoint gates for each parsed file. An asynchronous $DONE signal by itself proves no host success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail
def parse (ts : Tokens) : Option File :=
  Read.cleanup ts <|> Read.siblings ts

def Verified (asynchronous diagnostic strict : Bool) (effective : String) : Prop :=
  ∃ ts f t, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
    f.Result asynchronous diagnostic t

def Pass := Verified false false
def Diagnostic (asynchronous : Bool) := Verified asynchronous true

variable {src header body effective : String} {ts : Tokens} {f : File}
  {asynchronous diagnostic strict : Bool}

theorem verified (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f)
    (ok : f.verify asynchronous diagnostic = true) (strict : Bool) :
    Verified asynchronous diagnostic strict (script strict src) := by
  obtain ⟨last,result⟩ := File.verify_iff.mp ok
  exact ⟨ts,f,last,lexedWith lexAll bind comment tokens strict,parsed,result⟩

theorem pass (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f)
    (ok : f.check = true) (strict : Bool) : Pass strict (script strict src) :=
  verified bind comment tokens parsed ok strict

theorem diagnose (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f)
    (ok : f.diagnostic asynchronous = true) (strict : Bool) :
    Diagnostic asynchronous strict (script strict src) :=
  verified bind comment tokens parsed ok strict

theorem Verified.checked (ok : Verified asynchronous diagnostic strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.verify asynchronous diagnostic = true := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  exact ⟨ts,f,lex,parsed,File.verify_iff.mpr ⟨last,done⟩⟩

theorem Pass.completed (ok : Pass strict effective) :
    ∃ ts f t, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.Execution t ∧ t.visits = cleanupVisits ∧
      t.settled 1 = some Async.unitResult ∧ t.world.tasks.queue = [] ∧
      t.world.tasks.unhandled = [] ∧ t.world.host.reports = [] := by
  obtain ⟨ts,f,t,lex,parsed,result⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,empty⟩ := result.effects
  refine ⟨_,_,_,lex,parsed,result.execution,?_,?_,empty,result.checkpoint.2,result.checkpoint.1⟩
  · have visits := congrArg Summary.visits result.outcome
    have mode := result.mode
    cases f with
    | cleanup _ _ _ => exact visits
    | siblings _ _ => cases mode
  · have mode := result.mode
    have why := result.reason
    have child := result.child
    cases f with
    | cleanup seed action _ =>
      cases seed <;> cases action <;> first | exact child | cases why
    | siblings _ _ => cases mode

theorem Diagnostic.evidence (ok : Diagnostic asynchronous strict effective) :
    ∃ ts f t, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.Execution t ∧ f.check = false ∧ t.world.tasks.queue = [] ∧
      t.world.tasks.unhandled = [1] ∧
      t.world.host.reports = (if asynchronous then [Async.undef] else []) ∧
      t.settled 1 = some (.rejected (if asynchronous then .object 0 else Async.undef)) ∧
      t.errors = (if asynchronous then [0] else []) := by
  obtain ⟨ts,f,t,lex,parsed,result⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,empty⟩ := result.effects
  refine ⟨_,_,_,lex,parsed,result.execution,?_,empty,result.checkpoint.2,result.checkpoint.1,?_⟩
  · cases eq : f.check with
    | false => rfl
    | true => cases (result.exclusive (b := false) (e := false) eq).2
  · have mode := result.mode
    cases f with
    | siblings seed b =>
      cases mode
      obtain ⟨_,bad,late,_⟩ := second_after_error result
      exact ⟨late,bad⟩
    | cleanup seed action _ =>
      cases mode
      have errors := congrArg Summary.errors result.outcome
      have late := result.child
      have why := result.reason
      cases seed <;> cases action <;> first | exact ⟨late,errors⟩ | cases why

end JsProof.Test262.PromiseTail
