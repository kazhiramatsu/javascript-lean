import FlowLinearGuard

/-! Pointwise continuation equations for partial expressions. Each
proof inspects only the chosen successful input. The failure branch
does not require a proof about an unexecuted continuation. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear

variable {A B S : Type}

theorem continue_eq {x : Option A} {k f : A → Option B}
    (same : ∀ a, k a = f a) : (x >>= k) = (x >>= f) := by
  cases x with
  | none => rfl
  | some a => exact same a

theorem lookup_eq {x : Option A} {k : A → Code S B} {s : S} {f : A → Option (B × S)}
    (same : ∀ a, effect (k a) s = f a) :
    effect (fetch x k) s = (x >>= f) := by
  rw [lookup]; exact continue_eq same

theorem store_lookup {x : Option A} {k : A → Code S Unit} {s : S} {f : A → Option S}
    (same : ∀ a, store (k a) s = f a) :
    store (fetch x k) s = (x >>= f) := by
  rw [store_fetch]; exact continue_eq same

theorem store_on {x : Code S A} {k : A → Code S Unit} {s : S}
    {out : Option (A × S)} {f : A × S → Option S}
    (first : effect x s = out) (same : ∀ a t, store (k a) t = f (a,t)) :
    store (x.bind k) s = (out >>= f) := by
  rw [store_bind,first]
  apply continue_eq
  rintro ⟨a,t⟩; exact same a t

theorem store_after {x y : Code S Unit} {s : S} {out : Option S} {f : S → Option S}
    (first : store x s = out) (same : ∀ t, store y t = f t) :
    store (x.bind fun _ => y) s = (out >>= f) := by
  rw [store_then,first]; exact continue_eq same

end JsProof.Flow.Linear
