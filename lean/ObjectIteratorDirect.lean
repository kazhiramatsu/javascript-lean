import ObjectKeyedConstructor
import IteratorSpread

/-!
GetIteratorDirect, IteratorStep, IteratorStepValue (§§7.4.2, 7.4.6–10).
The same heap, Call and ordinary Get as in the keyed constructors feed
the spread machine. A missing semantic rule or insufficient prototype
fuel is an unsupported observation, never a catchable JS exception.
Only live records are passed to advance. Move.finished records [[Done]].
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

variable {S : Type}

abbrev Record := Spread.Record ObjectId Value
abbrev Reply (S A : Type) := Spread.Reply (Heap S) (Option Reason) A

def direct (ops : Hooks S) (h : Heap S) (i : ObjectId) : Option (Outcome S Record) := do
  let got ← get ops.call h i nextKey (.object i) h.nodes.length
  return Outcome.map (fun fn => ⟨i,fn⟩) got

def Captured (ops : Hooks S) (h : Heap S) (i : ObjectId) (out : Outcome S Record) :=
  ∃ got, Get ops.call h i nextKey (.object i) h.nodes.length got ∧
    Outcome.map (fun fn => (⟨i,fn⟩ : Record)) got = out

theorem direct_iff {ops : Hooks S} {h i out} :
    direct ops h i = some out ↔ Captured ops h i out := by
  unfold direct
  cases read : get ops.call h i nextKey (.object i) h.nodes.length with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,obs,_⟩; cases read.symm.trans (get_iff.mp obs)
  | some got =>
    constructor
    · intro eq; cases eq; exact ⟨got,get_iff.mpr read,rfl⟩
    · rintro ⟨_,obs,rfl⟩
      cases Option.some.inj (read.symm.trans (get_iff.mp obs))
      rfl

theorem capture_once {ops : Hooks S} {h i fn t}
    (obs : Get ops.call h i nextKey (.object i) h.nodes.length (.normal fn,t)) :
    direct ops h i = some (.normal ⟨i,fn⟩,t) :=
  direct_iff.mpr ⟨_,obs,rfl⟩

def reply {A : Type} (h : Heap S) : Option (Outcome S A) → Reply S A
  | none => (.error none,h)
  | some (.typeError,t) => (.error (some .typeError),t)
  | some (.throwValue e,t) => (.error (some (.thrown e)),t)
  | some (.normal v,t) => (.ok v,t)

def read (ops : Hooks S) (k : Key) (h : Heap S) (i : ObjectId) : Reply S Value :=
  reply h (get ops.call h i k (.object i) h.nodes.length)

def advance (ops : Hooks S) (h : Heap S) (i : ObjectId) (fn : Value) : Reply S ObjectId :=
  match Keyed.Constructor.call ops h i [] fn with
  | (.typeError,t) => (.error (some .typeError),t)
  | (.throwValue e,t) => (.error (some (.thrown e)),t)
  | (.normal (.object id),t) => (.ok id,t)
  | (.normal _,t) => (.error (some .typeError),t)

def done (ops : Hooks S) (h : Heap S) (id : ObjectId) : Reply S Bool :=
  match read ops doneKey h id with
  | (.error e,t) => (.error e,t)
  | (.ok v,t) => (.ok (Properties.truthy v),t)

def item (ops : Hooks S) (value : Bool) (h : Heap S) (id : ObjectId) : Reply S Value :=
  if value then read ops valueKey h id else (.ok (.object id),h)

/-- GetIterator for an object with the well-known iterator symbol.
The direct protocol enters after acquisition, so ignores both the
receiver and symbol here. No dummy implementations are required. -/
def operations (ops : Hooks S) (value : Bool) (self : ObjectId) (iterator : SymbolId) :
    Spread.Ops (Heap S) (Option Reason) Value ObjectId ObjectId Value where
  method h := match read ops (.symbol iterator) h self with
    | (.ok (.object fn),t) =>
      if ops.callable t fn then (.ok (.object fn),t) else (.error (some .typeError),t)
    | (.ok _,t) => (.error (some .typeError),t)
    | (.error e,t) => (.error e,t)
  iterator h fn := advance ops h self fn
  capture := read ops nextKey
  advance := advance ops
  done := done ops
  value := item ops value

inductive Move where
  | failed (whereAt : Spread.Access) (reason : Reason)
  | exhausted
  | item (v : Value)

def Move.finished : Move → Bool
  | .item _ => false
  | _ => true

def observed : Spread.Move (Heap S) (Option Reason) Value → Option (Move × Heap S)
  | .stop (.abrupt _ none) _ => none
  | .stop (.abrupt atOp (some reason)) h => some (.failed atOp reason,h)
  | .stop .exhausted h => some (.exhausted,h)
  | .item v h => some (.item v,h)

/-- Set the value switch to false when skipping an element (drop).
The successful item is then the iterator result object itself. -/
def step (ops : Hooks S) (value : Bool) (r : Record) (h : Heap S) : Option (Move × Heap S) :=
  observed (Spread.stepValue (operations ops value r.iterator 0) r h)

theorem step_agrees (ops : Hooks S) (value : Bool) (r : Record) (h : Heap S)
    (self : ObjectId) (iterator : SymbolId) :
    step ops value r h = observed (Spread.stepValue (operations ops value self iterator) r h) := rfl

theorem step_unfold (ops : Hooks S) (value : Bool) (r : Record) (h : Heap S) :
    step ops value r h = observed (match advance ops h r.iterator r.method with
      | (.error e,s) => .stop (.abrupt .advance e) s
      | (.ok obj,s) => match done ops s obj with
        | (.error e,t) => .stop (.abrupt .done e) t
        | (.ok true,t) => .stop .exhausted t
        | (.ok false,t) => match item ops value t obj with
          | (.error e,u) => .stop (.abrupt .value e) u
          | (.ok v,u) => .item v u) := by
  unfold step Spread.stepValue
  dsimp only [operations]
  cases advance ops h r.iterator r.method with
  | mk result s =>
    cases result with
    | error => rfl
    | ok obj =>
      dsimp only
      cases done ops s obj with
      | mk d t =>
        cases d with
        | error => rfl
        | ok b =>
          cases b
          · dsimp only
            cases item ops value t obj with
            | mk ans => cases ans <;> rfl
          · rfl

theorem step_non_callable {ops : Hooks S} {h : Heap S} {i fn}
    (nc : ops.callable h fn = false) (value : Bool) :
    step ops value ⟨i,.object fn⟩ h = some (.failed .advance .typeError,h) := by
  have eq : advance ops h i (.object fn) = (.error (some .typeError),h) := by
    rw [advance,Keyed.Constructor.call,nc]
    rfl
  rw [step_unfold]
  dsimp only
  rw [eq]
  rfl

theorem step_non_object {ops : Hooks S} {h t : Heap S} {r : Record} {p : Datum}
    (call : Keyed.Constructor.call ops h r.iterator [] r.method = (.normal (.primitive p),t))
    (value : Bool) : step ops value r h = some (.failed .advance .typeError,t) := by
  unfold step Spread.stepValue
  have eq : (operations ops value r.iterator 0).advance h r.iterator r.method =
      (.error (some .typeError),t) := by
    change advance ops h r.iterator r.method = _
    rw [advance,call]
  rw [eq]
  rfl

end JsProof.Objects.Iteration
