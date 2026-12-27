import IteratorSpread

/-! Order and exception laws for synchronous spread. The capture action
runs once. Every yielded item requires next, done and value in order.
Once done is true no value property is observed, and no later step runs
after an abrupt completion. -/
set_option backward.match.sparseCases false

namespace JsProof.Spread

variable {S E M I R A : Type} {ops : Ops S E M I R A} {s s₁ s₂ final : S}
  {fn next : M} {it : I} {pair : R} {x : A} {e : E} {r : Record I M} {fuel : Nat}

theorem lookup_failure (bad : ops.method s = (.error e,final)) (fuel : Nat) :
    expand ops s fuel = some ⟨.abrupt .method e,final,[]⟩ := by
  rw [expand,acquire,bad]

theorem iterator_failure (got : ops.method s = (.ok fn,s₁))
    (bad : ops.iterator s₁ fn = (.error e,final)) (fuel : Nat) :
    expand ops s fuel = some ⟨.abrupt .iterator e,final,[]⟩ := by
  simp only [expand,acquire,got,bad]

theorem capture_failure (got : ops.method s = (.ok fn,s₁))
    (called : ops.iterator s₁ fn = (.ok it,s₂)) (bad : ops.capture s₂ it = (.error e,final))
    (fuel : Nat) : expand ops s fuel = some ⟨.abrupt .capture e,final,[]⟩ := by
  simp only [expand,acquire,got,called,bad]

theorem captured_once (got : ops.method s = (.ok fn,s₁))
    (called : ops.iterator s₁ fn = (.ok it,s₂)) (saved : ops.capture s₂ it = (.ok next,final))
    (fuel : Nat) : expand ops s fuel = collect ops ⟨it,next⟩ final fuel := by
  simp only [expand,acquire,got,called,saved]

theorem advance_failure (bad : ops.advance s r.iterator r.method = (.error e,final))
    (fuel : Nat) : collect ops r s (fuel+1) = some ⟨.abrupt .advance e,final,[]⟩ := by
  rw [collect,stepValue,bad]

theorem done_failure (hit : ops.advance s r.iterator r.method = (.ok pair,s₁))
    (bad : ops.done s₁ pair = (.error e,final)) (fuel : Nat) :
    collect ops r s (fuel+1) = some ⟨.abrupt .done e,final,[]⟩ := by
  simp only [collect,stepValue,hit,bad]

theorem done_skips_value (hit : ops.advance s r.iterator r.method = (.ok pair,s₁))
    (finished : ops.done s₁ pair = (.ok true,final)) (fuel : Nat) :
    collect ops r s (fuel+1) = some ⟨.exhausted,final,[]⟩ := by
  simp only [collect,stepValue,hit,finished]

theorem value_failure (hit : ops.advance s r.iterator r.method = (.ok pair,s₁))
    (more : ops.done s₁ pair = (.ok false,s₂))
    (bad : ops.value s₂ pair = (.error e,final)) (fuel : Nat) :
    collect ops r s (fuel+1) = some ⟨.abrupt .value e,final,[]⟩ := by
  simp only [collect,stepValue,hit,more,bad]

theorem item_iff :
    stepValue ops r s = .item x final ↔
      ∃ pair s₁ s₂, ops.advance s r.iterator r.method = (.ok pair,s₁) ∧
        ops.done s₁ pair = (.ok false,s₂) ∧ ops.value s₂ pair = (.ok x,final) := by
  constructor
  · intro ok
    rw [stepValue] at ok
    split at ok
    · cases ok
    · next hit =>
      split at ok
      · cases ok
      · cases ok
      · next more =>
        split at ok
        · cases ok
        · next value => cases ok; exact ⟨_,_,_,hit,more,value⟩
  · rintro ⟨_,_,_,hit,more,value⟩
    simp only [stepValue,hit,more,value]

-- An ordered sequence of values obtained before a final operation.
inductive Prefix (ops : Ops S E M I R A) (r : Record I M) : S → List A → S → Prop where
  | empty : Prefix ops r entry [] entry
  | more : ops.advance entry r.iterator r.method = (.ok result,t) →
      ops.done t result = (.ok false,u) → ops.value u result = (.ok a,v) →
      Prefix ops r v xs w → Prefix ops r entry (a :: xs) w

theorem visits_iff {exit : End E} {items : List A} :
    Visits ops r s ⟨exit,final,items⟩ ↔
      ∃ last, Prefix ops r s items last ∧ stepValue ops r last = .stop exit final := by
  induction items generalizing s with
  | nil =>
    constructor
    · intro steps
      cases steps with
      | stop hit => exact ⟨_,.empty,hit⟩
    · rintro ⟨last,prior,hit⟩
      cases prior
      exact .stop hit
  | cons a items ih =>
    constructor
    · intro steps
      have go {out : Receipt S E A} (steps : Visits ops r s out)
          (eq : out = ⟨exit,final,a :: items⟩) :
          ∃ last, Prefix ops r s (a :: items) last ∧ stepValue ops r last = .stop exit final := by
        cases steps with
        | stop => cases eq
        | @item _ _ _ rest hit tail =>
          obtain ⟨endState,next,values⟩ := rest
          cases eq
          obtain ⟨_,_,_,one,two,three⟩ := item_iff.mp hit
          obtain ⟨_,prior,stop⟩ := ih.mp tail
          exact ⟨_,.more one two three prior,stop⟩
      exact go steps rfl
    · rintro ⟨last,prior,hit⟩
      cases prior with
      | more one two three tail =>
        exact .item (item_iff.mpr ⟨_,_,_,one,two,three⟩) (ih.mpr ⟨_,tail,hit⟩)

end JsProof.Spread
