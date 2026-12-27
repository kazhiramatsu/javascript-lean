import Test262AsyncPromiseInvokeSyntax

/-!
IteratorClose (ECMA-262, 16th edition, §7.4.11). Lookup and invocation
can change the state, including when either throws. Step 5 gives priority
to the incoming throw before the inner result and object checks. This is
different from a JavaScript finally block. See JSCERT.md.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInvoke
open AsyncPromiseIter (Trace countEvent)

inductive Cleanup where
  | missing
  | result (object : Bool)
  | abrupt (reason : Reason)
  deriving Repr

def Closing.perform : Closing → Cleanup × Trace
  | .absent => (.missing,[.returnGet])
  | .method object => (.result object,[.returnGet,.close,.returned])
  | .throws => (.abrupt .cleanup,[.returnGet,.close,.returned])
  | .getterThrows => (.abrupt .cleanup,[.returnGet])

def afterCleanup (saved : Except Reason Unit) (inner : Cleanup) : Except Reason Unit :=
  match saved with
  | .error reason => .error reason
  | .ok _ =>
    match inner with
    | .missing | .result true => .ok ()
    | .abrupt error => .error error
    | .result false => .error .typeError

def close (ret : Closing) (saved : Except Reason Unit) (before : Trace) :
    Except Reason Unit × Trace :=
  let (inner,changes) := ret.perform
  (afterCleanup saved inner,before ++ changes)

theorem prior_throw (ret : Closing) (reason : Reason) (before : Trace) :
    close ret (.error reason) before =
      (.error reason,before ++ ret.perform.2) := rfl

theorem normal_primitive (before : Trace) :
    close (.method false) (.ok ()) before =
      (.error .typeError,before ++ [.returnGet,.close,.returned]) := rfl

theorem normal_throw (before : Trace) :
    close .throws (.ok ()) before =
      (.error .cleanup,before ++ [.returnGet,.close,.returned]) := rfl

def Closing.called : Closing → Nat
  | .method _ | .throws => 1
  | .absent | .getterThrows => 0

theorem close_effects (ret : Closing) (saved : Except Reason Unit) (before : Trace) :
    let after := (close ret saved before).2
    countEvent .returnGet after = countEvent .returnGet before + 1 ∧
    countEvent .close after = countEvent .close before + ret.called ∧
    countEvent .returned after = countEvent .returned before + ret.called ∧
    countEvent .increment after = countEvent .increment before := by
  change countEvent _ (before ++ ret.perform.2) = _ ∧
    countEvent _ (before ++ ret.perform.2) = _ ∧
    countEvent _ (before ++ ret.perform.2) = _ ∧
    countEvent _ (before ++ ret.perform.2) = _
  simp only [AsyncPromiseIter.count_append]
  cases ret <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem iterator_close (ret : Closing) (reason : Reason) (before : Trace) :
    let result := close ret (.error reason) before
    result.1 = .error reason ∧
    result.2 = before ++ AsyncPromiseIter.close (ret.called == 1) false := by
  cases ret <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncPromiseInvoke
