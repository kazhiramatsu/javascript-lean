import FlowCallParameterProbe

/-!
The caller supplies an empty ticket. A preceding elision may already
have exhausted this iterator. Collect the tail and step the fresh
rest array separately. The two requests log exactly two done steps
regardless of the previous iterator history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallParameterComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region parameters variables globals)
open ParameterScopeComposition (dispatch dispatch_eq read read_eq put put_eq assign assign_eq
  resolve resolve_eq invoke invoke_eq deliver deliver_eq save save_eq mapped on_store)
open Values (Datum Text)
open CallParameter (Form Activation Output firstName lastName route initializer seed slot interval)
open CallParameter.Rest (remainder first finalState)
variable {s t : Store} {x y : Activation} {v w : Datum} {form : Form}
  {early request : Bool}
variable {i j : Iter} {out : Output} {outer inner : Datum}

open Destructuring (Action Cursor step restValues)

def accept {A : Type} (op : Action A) : Code Iter A :=
  .read fun it => fetch (op.run it) fun
    | (.ok v,t) => .write t (.done v)
    | (.error _,_) => .blocked "abrupt default iterator"

theorem accept_iff {A : Type} {op : Action A} {a : A} :
    Trace (accept op) i a j ↔ op.run i = some (.ok a,j) := by
  rw [Trace,trace_iff,accept,effect,Flow.Linear.lookup]
  constructor
  · cases op.run i with
    | none => intro no;cases no
    | some pair =>
      obtain ⟨result,t⟩ := pair
      cases result <;> intro ok <;> cases ok <;> rfl
  · intro yes;rw [yes];rfl

def prior (early : Bool) : Code Iter Cursor :=
  if early then (accept (step true (.array []))).bind fun
    | none => .done .done
    | some _ => .blocked "first argument supplied"
  else .done (.array [])

def collect (f : Form) (early : Bool) : Code Iter Cursor :=
  (isolate ({} : Store) (dispatch f.target none)).bind fun receipt =>
    match receipt.1.args with
    | [] => prior early
    | _ => .blocked "nonempty argument list"

theorem collect_eq (f early it) :
    effect (collect f early) it = some (remainder early,first early it) := by
  rw [collect,sequence,isolate_eq,dispatch_eq,(CallParameter.dispatched_empty f).1]
  cases early <;> rfl

def element (c : Cursor) : Code Iter Unit :=
  (accept (restValues c)).bind fun xs =>
    (accept (step true (.array xs))).bind fun
      | none => .done ()
      | some _ => .blocked "rest default not needed"

theorem element_eq (early it) :
    store (element (remainder early)) (first early it) = some (finalState it) := by
  cases early <;> rfl

theorem done (it : Iter) :
    Trace (accept (restValues .done)) it [] it ∧
    Trace (accept (step true .done)) it none it :=
  ⟨accept_iff.mpr (CallParameter.Rest.done_once it).2,
    accept_iff.mpr (CallParameter.Rest.done_once it).1⟩

def attempt (f : Form) (early : Bool) (outer inner : Datum) (request : Bool) :
    Code Iter Output :=
  (collect f early).bind fun c =>
  (isolate (seed early outer) (before early)).bind fun p =>
  (element c).bind fun _ => finish f early inner request p.2

theorem attempt_eq (f early outer inner request it) :
    effect (attempt f early outer inner request) it =
      (CallParameter.attempt f early outer inner request it).map fun value =>
        (value,finalState it) := by
  rw [attempt,sequence,collect_eq,CallParameter.attempt,CallParameter.Rest.collect_ok]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,isolate_eq,store_effect,before_eq]
  cases CallParameter.before early outer with
  | none => rfl
  | some a =>
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [resume,element_eq,CallParameter.Rest.rest_empty]
    exact finish_eq ..

theorem attempt_iff :
    Trace (attempt form early outer inner request) i out j ↔
      request = form.resume ∧ out = ⟨outer,inner,inner,finalState i⟩ ∧ j = finalState i := by
  rw [Trace,trace_iff,attempt_eq]
  constructor
  · cases h : CallParameter.attempt form early outer inner request i with
    | none => intro no;cases no
    | some r =>
      intro yes;cases yes
      obtain ⟨turn,output⟩ := CallParameter.attempt_iff.mp h
      exact ⟨turn,output,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; rw [CallParameter.ready];rfl

theorem withheld :
    effect (attempt form early outer inner (!form.resume)) i = none := by
  rw [attempt_eq,CallParameter.no_turn];rfl

end JsProof.Test262.CallParameterComposition
