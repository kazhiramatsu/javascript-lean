import ObjectIteratorFlattenable

/-!
ECMA-262 (2026) §27.1.3.2.1 steps 1–2, after evaluating arguments.
Capture @@iterator and the original receiver for every argument in
order. Nullish methods are errors. No iterator is opened at this point.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Concat
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)
variable {S : Type}

structure Input where
  receiver : ObjectId
  method : ObjectId

def methodOf (ops : Hooks S) (owner : ObjectId) : Outcome S Value → Outcome S Input
  | (.normal (.object f),h) =>
    if ops.callable h f then (.normal ⟨owner,f⟩,h) else (.typeError,h)
  | (.normal _,h) => (.typeError,h)
  | (.typeError,h) => (.typeError,h)
  | (.throwValue e,h) => (.throwValue e,h)

def capture (ops : Hooks S) (symbol : SymbolId) (h : Heap S) : Value → Option (Outcome S Input)
  | .object i => (get ops.call h i (.symbol symbol) (.object i) h.nodes.length).map (methodOf ops i)
  | _ => some (.typeError,h)

inductive Acquired (ops : Hooks S) (sym : SymbolId) (h : Heap S) : Value → Outcome S Input → Prop
  | primitive : Acquired ops sym h (.primitive p) (.typeError,h)
  | symbol : Acquired ops sym h (.symbol s) (.typeError,h)
  | object (read : Get ops.call h i (.symbol sym) (.object i) h.nodes.length got) :
      Acquired ops sym h (.object i) (methodOf ops i got)

def prepare (ops : Hooks S) (sym : SymbolId) :
    Heap S → List Value → Option (Outcome S (List Input))
  | h,[] => some (.normal [],h)
  | h,v::vs => do
    let (exit,t) ← capture ops sym h v
    match exit with
    | .normal i => return (← prepare ops sym t vs).map (i :: ·)
    | .typeError => return (.typeError,t)
    | .throwValue e => return (.throwValue e,t)

inductive Prepared (ops : Hooks S) (sym : SymbolId) :
    Heap S → List Value → Outcome S (List Input) → Prop
  | empty : Prepared ops sym h [] (.normal [],h)
  | invalid (bad : Acquired ops sym h v (.typeError,t)) :
      Prepared ops sym h (v::vs) (.typeError,t)
  | thrown (bad : Acquired ops sym h v (.throwValue e,t)) :
      Prepared ops sym h (v::vs) (.throwValue e,t)
  | next (one : Acquired ops sym h v (.normal i,t)) (later : Prepared ops sym t vs out) :
      Prepared ops sym h (v::vs) (out.map (i :: ·))

variable {ops : Hooks S} {sym : SymbolId} {h t : Heap S} {v : Value} {vs : List Value}
  {got : Outcome S Input} {out : Outcome S (List Input)}

theorem capture_iff : capture ops sym h v = some got ↔ Acquired ops sym h v got := by
  constructor
  · intro ok
    cases v with
    | primitive => cases ok;exact .primitive
    | symbol => cases ok;exact .symbol
    | object i =>
      obtain ⟨_,read,rfl⟩ := Assign.map_some ok
      exact .object (get_iff.mpr read)
  · intro ok
    cases ok with
    | primitive | symbol => rfl
    | object read => rw [capture,get_iff.mp read];rfl

theorem prepare_iff : prepare ops sym h vs = some out ↔ Prepared ops sym h vs out := by
  constructor
  · intro ok
    induction vs generalizing h out with
    | nil => cases ok;exact .empty
    | cons v vs ih =>
      obtain ⟨⟨exit,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
      cases exit with
      | typeError => cases rest;exact .invalid (capture_iff.mp read)
      | throwValue => cases rest;exact .thrown (capture_iff.mp read)
      | normal i =>
        obtain ⟨_,later,eq⟩ := Assign.bind_some_iff.mp rest
        cases eq
        exact .next (capture_iff.mp read) (ih later)
  · intro ok
    induction ok with
    | empty => rfl
    | invalid bad | thrown bad => rw [prepare,capture_iff.mpr bad];rfl
    | next one _ later =>
      refine Assign.bind_some_iff.mpr ⟨_,capture_iff.mpr one,?_⟩
      exact Assign.bind_some_iff.mpr ⟨_,later,rfl⟩

theorem Prepared.unique {other} (a : Prepared ops sym h vs out) (b : Prepared ops sym h vs other) :
    out = other := Option.some.inj ((prepare_iff.mpr a).symm.trans (prepare_iff.mpr b))

theorem captured_receiver {i} (ok : Acquired ops sym h v (.normal i,t)) :
    v = .object i.receiver ∧ ops.callable t i.method = true ∧
    Get ops.call h i.receiver (.symbol sym) v h.nodes.length (.normal (.object i.method),t) := by
  cases v with
  | primitive | symbol => cases ok
  | object id =>
    have run := capture_iff.mpr ok
    obtain ⟨⟨exit,u⟩,got,eq⟩ := Assign.map_some run
    cases exit with
    | normal f =>
      cases f with
      | object fn =>
        rw [methodOf] at eq
        split at eq
        next yes => cases eq;exact ⟨rfl,yes,get_iff.mpr got⟩
        · cases eq
      | _ => cases eq
    | _ => cases eq

theorem order {inputs} (ok : Prepared ops sym h vs (.normal inputs,t)) :
    inputs.map (fun i => Value.object i.receiver) = vs := by
  have run := prepare_iff.mpr ok
  clear ok
  induction vs generalizing h inputs with
  | nil => cases run;rfl
  | cons v vs ih =>
    obtain ⟨⟨exit,u⟩,one,rest⟩ := Assign.bind_some_iff.mp run
    cases exit with
    | normal i =>
      obtain ⟨⟨r,z⟩,later,eq⟩ := Assign.bind_some_iff.mp rest
      cases r with
      | normal xs =>
        cases eq
        rw [List.map_cons,ih later,(captured_receiver (capture_iff.mp one)).1]
      | _ => cases eq
    | _ => cases rest

end Concat

end JsProof.Objects.Iteration
