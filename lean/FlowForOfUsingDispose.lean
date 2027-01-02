import FlowForOfScopeFrames
import FlowQueue
import Test262ForOfUsingDispose

/-!
Draft resource management in a synchronous iterator. Register the
method before initializing the binding. Dispatch with the resource as
receiver and zero arguments. Only an asynchronous method needs an Await
job, whose queue and final rejection state belong to this iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfUsingComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Table)
open ForOf.Using (Hint Record AwaitState value record method success)
variable {k : Hint} {env : Environment} {s t : Memory} {x n : Nat}
  {f : Closure} {stack rest : List Record} {jobs : List (Async.Job Nat)}

def register (kind : Hint) (i : Nat) (obj : Objects.Object) : Code (List Record) Unit :=
  fetch (obj.own kind.key) fun d => match d with
    | .data (.object r) _ _ _ =>
      insist (decide (r = method i)) (.read fun a => .write (a ++ [⟨kind,value i,r⟩]) (.done ()))
    | _ => .blocked "no empty disposal method"

theorem register_iff {obj : Objects.Object} : Trace (register k x obj) stack () rest ↔
    ForOf.Using.add k x obj stack = some rest := by
  rw [Trace,trace_iff,register,Flow.Linear.lookup,ForOf.Using.add]
  cases obj.own k.key with
  | none => simp only [Bind.bind,Option.bind,reduceCtorEq]
  | some d =>
    cases d with
    | accessor => simp only [Bind.bind,Option.bind,effect,reduceCtorEq]
    | data v _ _ _ =>
      cases v with
      | symbol | primitive => simp only [Bind.bind,Option.bind,effect,reduceCtorEq]
      | object id =>
        by_cases same : id = method x
        · subst id
          simp only [Bind.bind,Option.bind,decide_true,insist,effect,guard,ite_true,
            Pure.pure,Option.some.injEq,Prod.mk.injEq,true_and]
        · simp only [Bind.bind,Option.bind,decide_eq_false same,insist,effect,guard,ite_eq_right same,ite_false,
            reduceCtorEq]

def release (kind : Hint) (i : Nat) : Code (List Record) ForOf.Using.Result :=
  .read fun a => match a with
    | [r] => fetch (ForOf.Using.call kind i r []) fun outcome => .write [] (.done outcome)
    | _ => .blocked "expected the current resource"

theorem release_iff {out : ForOf.Using.Result} :
    Trace (release k x) stack out rest ↔
      ∃ r, stack = [r] ∧ ForOf.Using.call k x r [] = some out ∧ rest = [] := by
  rw [Trace,trace_iff,release,effect]
  cases stack with
  | nil =>
    constructor
    · intro bad; nomatch bad
    · rintro ⟨_,bad,_⟩; cases bad
  | cons r rs =>
    cases rs with
    | cons =>
      constructor
      · intro bad; nomatch bad
      · rintro ⟨_,bad,_⟩; cases bad
    | nil =>
      rw [Flow.Linear.lookup]
      constructor
      · intro ran
        cases eq : ForOf.Using.call k x r [] with
        | none => rw [eq] at ran; cases ran
        | some y =>
          rw [eq] at ran
          change some (y, ([] : List Record)) = some (out,rest) at ran
          cases ran
          exact ⟨r,rfl,eq,rfl⟩
      · rintro ⟨a,eq,called,rfl⟩
        cases eq
        rw [called]
        rfl

def awaitMethod (ordinal : Nat) : Query.Op AwaitState :=
  let initial : Async.State Nat := {}
  fetch (initial.alloc.settle 0 success) fun resolved =>
    fetch (resolved.subscribe 0 ordinal) fun a => .done {tasks := a}

theorem await_iff {u : AwaitState} : Trace (awaitMethod n) () u () ↔
    ForOf.Using.schedule n = some u := by
  rw [Trace,Query.trace,awaitMethod,Query.lookup]
  rfl

def Resumed (ordinal : Nat) : ForOf.Using.Result → List (Async.Job Nat) → Prop
  | .empty,seen => seen = []
  | .fulfilled,seen => ∃ a b, Trace (awaitMethod ordinal) () a () ∧
    QueueComposition.Executes ForOf.Using.engine a seen b ∧
    b.tasks.unhandled = [] ∧ b.resumed = [(ordinal,success)]

theorem resumed_iff {out : ForOf.Using.Result} :
    Resumed n out jobs ↔ ForOf.Using.Resume n out jobs := by
  constructor
  · intro ready
    cases out with
    | empty => cases ready; exact .plain
    | fulfilled =>
      obtain ⟨a,b,init,run,post⟩ := ready
      exact .awaited (await_iff.mp init) (QueueComposition.executes_iff.mp run) post.1 post.2
  · intro ready
    cases ready with
    | plain => exact rfl
    | awaited init run ok settled =>
      exact ⟨_,_,await_iff.mpr init,QueueComposition.executes_iff.mpr run,ok,settled⟩

def Disposed (kind : Hint) (i ordinal : Nat) (a : List Record) (seen : List (Async.Job Nat))
    (last : List Record) : Prop :=
  ∃ result, Trace (release kind i) a result last ∧ Resumed ordinal result seen

theorem disposed_iff : Disposed k x n stack jobs rest ↔ ForOf.Using.Dispose k x n stack jobs rest := by
  constructor
  · rintro ⟨out,call,done⟩
    obtain ⟨r,rfl,ran,rfl⟩ := release_iff.mp call
    exact .release ran (resumed_iff.mp done)
  · intro disposed
    cases disposed with
    | release called ready =>
      exact ⟨_,release_iff.mpr ⟨_,rfl,called,rfl⟩,resumed_iff.mpr ready⟩

end JsProof.Test262.ForOfUsingComposition
