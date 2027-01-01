import FlowClassEvents
import FlowLinear

/-!
Evaluate a list with state-first steps, then expose the values in source
order. The laws only specify the empty input, the first item and its
continuation. The program splits at any prefix, with a shared store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear

variable {S A B : Type} {code : A → Code S B}
    {xs ys : List A} {vs ws : List B} {s t : S}

structure Collects (code : A → Code S B) (one : S → A → Option (S × B))
    (all : S → List A → Option (S × List B)) : Prop where
  step : ∀ x s, effect (code x) s = (one s x).map Prod.swap
  nil : ∀ s, all s [] = some (s,[])
  cons : ∀ s x xs, all s (x::xs) = do
    let (t,y) ← one s x
    let (u,ys) ← all t xs
    return (u,y::ys)

variable {one : S → A → Option (S × B)} {all : S → List A → Option (S × List B)}
  (h : Collects code one all)
include h

theorem Collects.effects (xs : List A) (s : S) :
    effect (Events.compile code xs) s = (all s xs).map Prod.swap := by
  induction xs generalizing s with
  | nil => rw [h.nil]; rfl
  | cons x xs ih =>
    rw [Events.compile,sequence,h.step,h.cons]
    cases one s x with
    | none => rfl
    | some p =>
      obtain ⟨t,v⟩ := p
      dsimp only [Option.bind_eq_bind,Option.map,Option.bind,Prod.swap]
      rw [sequence,ih]
      cases all t xs with
      | none => rfl
      | some q => cases q; rfl

theorem Collects.trace :
    VM.Trace expansion (VM.start (Events.compile code xs) s) (VM.start (.done vs) t) ↔
    all s xs = some (t,vs) := by
  rw [trace_iff,h.effects]
  cases all s xs with
  | none => constructor <;> intro eq <;> cases eq
  | some p =>
    cases p
    constructor <;> intro eq <;> cases eq <;> rfl

theorem Collects.append :
    all s (xs ++ ys) = some (t,vs) ↔
      ∃ first mid last,
        all s xs = some (mid,first) ∧ all mid ys = some (t,last) ∧ vs = first ++ last := by
  rw [← h.trace,Events.trace_append]
  constructor
  · rintro ⟨first,mid,last,left,right,eq⟩
    exact ⟨first,mid,last,h.trace.mp left,h.trace.mp right,eq⟩
  · rintro ⟨first,mid,last,left,right,eq⟩
    exact ⟨first,mid,last,h.trace.mpr left,h.trace.mpr right,eq⟩

end JsProof.Flow.Linear
