import Test262IteratorReleaseField

/-! An ignored next argument can be observed inside the source by
its default parameter and arguments.length. The caller of return
receives a new iterator-result object. A completed helper can be
resumed again without another invocation of the return method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRelease
open Objects
open GeneratorMeta (V)
open IteratorTrace (Cell Memory Response root stuck allocate)
open IteratorInputs (callback userNext)
open Keyed.Constructor (doneKey valueKey)
open IteratorPlan (Apply)
open Iteration.Guard (Context)
open Assignment.Closing (Hooks)

structure Spec where
  next : IteratorLive.Body
  finalizer : Finalizer
  raises : Bool
  deriving Repr, Lean.ToExpr

def returns (h : Memory) (f : Finalizer) (args : List V) : Response :=
  let extra := match f with
    | .flag _ false => []
    | _ => [(valueKey,Descriptor.fresh (args.headD .undef))]
  allocate h {prototype := some root, properties := (doneKey,.fresh (IteratorClosure.on true)) :: extra}

def leave (h : Memory) (i : ObjectId) (f : Finalizer) (args : List V) : Response :=
  match update h i f with
  | none => stuck h
  | some t => returns t f args

theorem left {h i f args out} (eq : leave h i f args = out)
    (clean : (IteratorTrace.data out.2).invalid = false) :
    ∃ t, update h i f = some t ∧ returns t f args = out := by
  unfold leave at eq
  split at eq
  · cases eq; cases clean
  next ok => exact ⟨_,ok,eq⟩

def body (h : Memory) (spec : Spec) (a : Apply) (args : List V) : Response :=
  match a.arg,args with
  | .callable f none,[v,.primitive (.number _)] =>
    if spec.raises then IteratorProxyValue.raise h
    else IteratorTrace.callback h v (.plain f)
  | _,_ => stuck h

def hook (spec : Spec) (i : ObjectId) (a : Apply) : Calls Cell :=
  fun fn self args h =>
    if fn == callback && self == .undef then body h spec a args
    else if fn == userNext then (IteratorLive.invoke i spec.next self args h).getD (stuck h)
    else if fn == IteratorClosure.userReturn && self == .object i then
      leave h i spec.finalizer args
    else IteratorInputs.hooks.call fn self args h

def hooks (spec : Spec) (i : ObjectId) (a : Apply) : Hooks Cell :=
  ⟨hook spec i a,fun h fn => fn == IteratorClosure.userReturn || IteratorInputs.hooks.callable h fn⟩

def context (spec : Spec) (i : ObjectId) (a : Apply) : Context Cell :=
  {IteratorInputs.context with hooks := hooks spec i a}

theorem next_invoked {spec i a self args h out}
    (eq : hook spec i a userNext self args h = out)
    (clean : (IteratorTrace.data out.2).invalid = false) :
    IteratorLive.invoke i spec.next self args h = some out := by
  change (IteratorLive.invoke i spec.next self args h).getD (stuck h) = out at eq
  cases got : IteratorLive.invoke i spec.next self args h with
  | none => rw [got] at eq; cases eq; cases clean
  | some z => rw [got] at eq; cases eq; rfl

open Iteration.Helper (Machine Resumed)

/-- The second request preserves all old nodes, including the
source's own closeCount property, and has a fresh done result. -/
theorem repeat_preserves {S : Type} {m : Machine S} {h first second q}
    (inactive : h.extra.phase ≠ .executing)
    (one : Resumed m h .leave first)
    (two : Resumed m first.2 q second) :
    ∃ j, second.1 = .normal (.object j) ∧
      IteratorResult.Created first.2 m.prototype .undef true j second.2 := by
  have finished := Iteration.Helper.returned_completed one inactive
  exact (Iteration.Helper.completed_stays finished two).2.2

end JsProof.Test262.IteratorRelease
