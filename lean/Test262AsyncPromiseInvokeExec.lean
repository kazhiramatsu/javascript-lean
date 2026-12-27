import Test262AsyncPromiseInvokeClose

/-!
ECMA-262 (2025) §§7.3.20, 27.2.4.1.1, 27.2.4.7.1. Arguments are prepared
before the combinator body runs. This profile admits only calls that fail
before a successful then subscription. The operations that do succeed are
handled by other profiles and cannot produce a witness via this reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInvoke
open AsyncPromiseIter (Trace Event countEvent bindSome)

structure Capability where
  lookupOwner : Receiver
  promiseConstructor : Receiver

def Receiver.construct : Receiver → Capability
  | .native => ⟨.native,.native⟩
  | .wrapper =>
    -- The recognized body returns new Promise(executor). As with ordinary
    -- function constructors, the explicit object replaces the fresh this.
    let result := Receiver.native
    ⟨.wrapper,result⟩

theorem Receiver.owner (c : Receiver) : c.construct.lookupOwner = c := by cases c <;> rfl

theorem Receiver.native_result (c : Receiver) : c.construct.promiseConstructor = .native := by
  cases c <;> rfl

inductive Callable where
  | intrinsic
  | poison (reason : Reason)
  deriving Repr

def getResolve : Resolve → Except Reason Callable
  | .builtin => .ok .intrinsic
  | .nonCallable => .error .typeError
  | .getThrows reason => .error reason
  | .callThrows reason => .ok (.poison reason)

structure Open where
  value : Value
  countNext : Bool
  ret : Closing

def getIterator : Input → Except Reason Open
  | .poisoned => .error .unreachable
  | .single x => .ok ⟨x,false,.absent⟩
  | .custom x counted ret => .ok ⟨x,counted,ret⟩

def Open.before (it : Open) : Trace :=
  [.resolveGet,.symbolGet,.enter,.nextGet,.advance] ++ AsyncPromiseIter.increment it.countNext ++
    [.doneGet,.valueGet]

/-- A failed operation following a successful step. An intrinsic resolve
acting on an ordinary promise with the same constructor preserves identity,
regardless of its status. The object's own then is still read and called. -/
def attempt (op : AsyncPromiseIter.Op) (config : Invocation) (fn : Callable)
    (x : Value) : Option Failure :=
  let owner := config.constructor.construct.lookupOwner
  match fn with
  | .poison reason => some ⟨.resolveCall owner,reason,[.resolveCall]⟩
  | .intrinsic =>
    match owner,x,config.andThen with
    | .native,.promise status,.getThrows =>
      some ⟨.thenGet status,.saved,[.resolveCall,.thenGet]⟩
    | .native,.promise status,.callThrows =>
      some ⟨.thenCall status op,.saved,[.resolveCall,.thenGet,.thenCall]⟩
    | _,_,_ => none

theorem same_promise (op : AsyncPromiseIter.Op) (status : State) :
    attempt op {andThen := .getThrows} .intrinsic (.promise status) =
      some ⟨.thenGet status,.saved,[.resolveCall,.thenGet]⟩ ∧
    attempt op {andThen := .callThrows} .intrinsic (.promise status) =
      some ⟨.thenCall status op,.saved,[.resolveCall,.thenGet,.thenCall]⟩ := ⟨rfl,rfl⟩

def follow (it : Open) (f : Failure) : Option Failure := do
  let (.error reason,log) := close it.ret (.error f.reason) (it.before ++ f.log) | none
  return ⟨f.stage,reason,log⟩

theorem follow_eq (it : Open) (f : Failure) :
    follow it f = some ⟨f.stage,f.reason,it.before ++ f.log ++ it.ret.perform.2⟩ := rfl

def firstFailure (op : AsyncPromiseIter.Op) (config : Invocation) (source : Input) :
    Option Failure := do
  match getResolve config.resolve with
  | .error reason => return ⟨.resolveGet,reason,[.resolveGet]⟩
  | .ok fn =>
    match getIterator source with
    | .error reason => return ⟨.iteratorGet,reason,[.resolveGet,.symbolGet]⟩
    | .ok it =>
      let f ← attempt op config fn it.value
      follow it f

/-- Delineate the three relevant evaluation boundaries. A lookup failure
cannot enter iteration. A failed acquisition cannot perform a step. Only
the last rule can consult an iterator's return method. -/
inductive Failed (op : AsyncPromiseIter.Op) (c : Invocation) (source : Input) :
    Failure → Prop where
  | lookup {r} :
    getResolve c.resolve = .error r →
    Failed op c source ⟨.resolveGet,r,[.resolveGet]⟩
  | acquire {fn r} :
    getResolve c.resolve = .ok fn → getIterator source = .error r →
    Failed op c source ⟨.iteratorGet,r,[.resolveGet,.symbolGet]⟩
  | close {fn it err} :
    getResolve c.resolve = .ok fn → getIterator source = .ok it →
    attempt op c fn it.value = some err →
    Failed op c source ⟨err.stage,err.reason,it.before ++ err.log ++ it.ret.perform.2⟩

theorem firstFailure_iff (op : AsyncPromiseIter.Op) (c : Invocation) (source : Input)
    (failed : Failure) : firstFailure op c source = some failed ↔ Failed op c source failed := by
  unfold firstFailure
  constructor
  · intro ran
    cases res : getResolve c.resolve <;> rw [res] at ran
    case error => cases ran; exact .lookup res
    case ok fn =>
      cases iter : getIterator source <;> rw [iter] at ran
      case error => cases ran; exact .acquire res iter
      case ok it =>
        obtain ⟨err,threw,ran⟩ := bindSome ran
        rw [follow_eq] at ran
        cases ran
        exact .close res iter threw
  · intro evidence
    cases evidence with
    | lookup res => rw [res]; rfl
    | acquire res iter => rw [res,iter]; rfl
    | close res iter threw =>
      rw [res,iter]
      simp only [threw,Option.bind_eq_bind,Option.bind_some,follow_eq]

theorem Failed.unique {op c source a b}
    (x : Failed op c source a) (y : Failed op c source b) : a = b :=
  Option.some.inj (((firstFailure_iff _ _ _ _).mpr x).symm.trans
    ((firstFailure_iff _ _ _ _).mpr y))

theorem before_iterator (op : AsyncPromiseIter.Op) (c : Invocation) (r : Reason)
    (bad : getResolve c.resolve = .error r) (source : Input) :
    firstFailure op c source = some ⟨.resolveGet,r,[.resolveGet]⟩ :=
  (firstFailure_iff _ _ _ _).mpr (.lookup bad)

theorem attempt_counts {op c fn x err} (threw : attempt op c fn x = some err) :
    countEvent .resolveCall err.log = 1 ∧ countEvent .returnGet err.log = 0 ∧
    countEvent .returned err.log = 0 ∧ countEvent .increment err.log = 0 := by
  cases fn with
  | poison => cases threw; exact ⟨rfl,rfl,rfl,rfl⟩
  | intrinsic =>
    obtain ⟨ctor,resolve,andThen⟩ := c
    cases ctor <;> cases x <;> cases andThen <;> cases threw <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem completed_step {op c source fn it err}
    (res : getResolve c.resolve = .ok fn) (iter : getIterator source = .ok it)
    (threw : attempt op c fn it.value = some err) :
    ∃ failed, firstFailure op c source = some failed ∧ failed.reason = err.reason ∧
      failed.stage = err.stage ∧ countEvent .resolveCall failed.log = 1 ∧
      countEvent .returnGet failed.log = 1 ∧ countEvent .returned failed.log = it.ret.called ∧
      countEvent .increment failed.log = it.countNext.toNat := by
  refine ⟨_,(firstFailure_iff _ _ _ _).mpr (.close res iter threw),rfl,rfl,?_⟩
  obtain ⟨resolve,inspect,called,counted⟩ := attempt_counts threw
  simp only [AsyncPromiseIter.count_append,resolve,inspect,called,counted]
  obtain ⟨_,count,ret⟩ := it
  cases count <;> cases ret <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseInvoke
