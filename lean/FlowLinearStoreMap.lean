import FlowLinear

/-!
Transport a program across a change of state representation. The
input map can differ from the output map during initialization.
This law preserves blocked instructions as well as every result.
It does not require either representation map to be injective.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Flow.Linear
variable {S T U A B : Type}
variable {f g h : S → T} {x : Code S A} {y : Code T A}


def StoreMap (before after : S → T) (x : Code S A) (y : Code T A) :=
  ∀ s, effect y (before s) = (effect x s).map fun r => (r.1,after r.2)

theorem StoreMap.done (f : S → T) (a : A) :
    StoreMap f f (.done a) (.done a) := fun _ => rfl

theorem StoreMap.bind {k : A → Code S B} {l : A → Code T B} (start : StoreMap f g x y)
    (next : ∀ a, StoreMap g h (k a) (l a)) : StoreMap f h (x.bind k) (y.bind l) := by
  intro s
  rw [sequence,sequence,start s]
  cases effect x s with
  | none => rfl
  | some result => exact next result.1 result.2

theorem StoreMap.comp {k l : T → U} {z : Code U A}
    (first : StoreMap f g x y) (second : StoreMap k l y z) :
    StoreMap (k ∘ f) (l ∘ g) x z := by
  intro s
  rw [Function.comp_apply,second,first]
  cases effect x s <;> rfl

theorem StoreMap.trace {s : S} {t : T} {a : A} (h : StoreMap f g x y) :
    VM.Trace expansion (VM.start y (f s)) (VM.start (.done a) t) ↔
      ∃ u, VM.Trace expansion (VM.start x s) (VM.start (.done a) u) ∧ g u = t := by
  rw [trace_iff,h s]
  constructor
  · cases hit : effect x s with
    | none => intro bad; cases bad
    | some result =>
      obtain ⟨value,u⟩ := result
      intro eq; cases eq
      exact ⟨u,trace_iff.mpr hit,rfl⟩
  · rintro ⟨u,run,rfl⟩
    rw [trace_iff.mp run]; rfl

theorem StoreMap.reflected {s t : S} {a : A} (h : StoreMap f g x y)
    (cancel : ∀ u v, g u = g v → u = v) :
    VM.Trace expansion (VM.start y (f s)) (VM.start (.done a) (g t)) ↔
      VM.Trace expansion (VM.start x s) (VM.start (.done a) t) := by
  rw [h.trace]
  constructor
  · rintro ⟨u,tr,eq⟩
    cases cancel u t eq
    exact tr
  · exact fun tr => ⟨t,tr,rfl⟩

end JsProof.Flow.Linear
