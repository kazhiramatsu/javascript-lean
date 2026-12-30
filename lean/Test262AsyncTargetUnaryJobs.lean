import Test262CallTargetFrame
import Test262DynamicUnaryRead
import Test262AsyncPromise

/-!
asyncTest receives a pending native promise. Resumption first checks the awaited value. A distinct reaction calls $DONE with no arguments on success or with the exact Test262Error on failure. Both branches end with no unhandled promise and no extra completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncTargetUnary
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)
open JsProof.Values (Text Number Datum)
open DynamicUnary (Operator)

inductive Tag where
  | resume | done
  deriving Repr, DecidableEq
abbrev World := Async.State Tag

def success : Async.Outcome := .fulfilled (.scalar .undef)
def failure : Async.Outcome := .rejected (.testError 0)

def start (strict : Bool) : Option World := do
  let e := CallTarget.call 6 strict 5 .absent []
  let someTarget ← CallTarget.getNewTarget [some e]
  let .primitive v := someTarget | none
  let w ← ({} : World).alloc.alloc.settle 1 (.fulfilled (.scalar v))
  let w ← w.subscribe 1 .resume
  w.alloc.subscribe 0 .done

def resume (w : World) (expected : Datum) : Option World := do
  let (.resume,.fulfilled (.scalar v))::rest := w.queue | none
  let cut := {w with queue := rest}
  cut.settle 0 (if Harness.same v expected then success else failure)

def report (w : World) : Option (List Async.Value × World) := do
  let (.done,out)::rest := w.queue | none
  let actual : List Async.Value := match out with
    | .fulfilled _ => []
    | .rejected e => [e]
  let cut := {w with queue := rest}
  return (actual,← cut.settle 2 success)

def Ended (strict : Bool) (expected : Datum) (result : Async.Outcome) (args : List Async.Value) :=
  ∃ before middle after,
    start strict = some before ∧
    before.lookup 0 = some (.pending [.done]) ∧
    before.lookup 1 = some (.settled success) ∧
    before.queue = [(.resume,success)] ∧ before.unhandled = [] ∧ report before = none ∧
    resume before expected = some middle ∧
    middle.lookup 0 = some (.settled result) ∧ middle.queue = [(.done,result)] ∧
    middle.unhandled = [] ∧
    report middle = some (args,after) ∧
    after.lookup 2 = some (.settled success) ∧ after.queue = [] ∧ after.unhandled = [] ∧
    report after = none ∧ resume after expected = none

theorem ended (strict : Bool) : Ended strict .undef success [] :=
  ⟨_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rejected (strict : Bool) (expected : Datum) (bad : expected ≠ .undef) :
    Ended strict expected failure [.testError 0] := by
  have failed : Harness.same .undef expected = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact bad ((Harness.same_iff _ _).mp h).symm
  let w := ({} : World).alloc.alloc
  let settled := w.notify 1 [] success
  let waiting := ({settled with queue := [(.resume,success)]} : World).alloc.put 0 (.pending [.done])
  let middle := ({waiting with queue := []} : World).notify 0 [.done] failure
  have resumed : resume waiting expected = some middle := by
    change ({waiting with queue := []} : World).settle 0
      (if Harness.same .undef expected then success else failure) = _
    rw [failed];rfl
  exact ⟨waiting,middle,_,rfl,rfl,rfl,rfl,rfl,rfl,resumed,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncTargetUnary
