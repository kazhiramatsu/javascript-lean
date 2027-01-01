import FlowClassInspect

/-! A read-only query may feed a stateful continuation or inspect
    another optional value without introducing a write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Query
variable {S A B : Type} {s : S} {x : Code S A} {f : Option A}

theorem Reads.then_do {k : A → Code S B} {g : A → Option (B × S)}
    (first : Reads s x f) (next : ∀ a, effect (k a) s = g a) :
    effect (x.bind k) s = (f >>= g) := by
  unfold Reads at first
  rw [sequence,first]
  cases f with
  | none => rfl
  | some a => exact next a

theorem Reads.visit {v : Option A} {k : A → Code S B} {g : A → Option (B × S)}
    (next : ∀ a, effect (k a) s = g a) :
    effect (Linear.fetch v k) s = (v >>= g) := by
  cases v with
  | none => rfl
  | some a => exact next a

theorem Reads.map {k : A → B} (first : Reads s x f) :
    Reads s (x.bind fun a => .done (k a)) (do return k (← f)) :=
  first.bind (fun _ => rfl)

theorem Reads.take (v : Option A) : Reads s (Linear.fetch v .done) v := by
  cases v <;> rfl

end JsProof.Flow.Linear.Query
