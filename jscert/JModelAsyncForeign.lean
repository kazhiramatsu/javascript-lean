import JModelAsyncRealm
import Test262AsyncFactoryForeign

/-!
Both constructor families observe the newTarget realm's function base.
Only the generator also inspects a fresh instance prototype, whose own
parent belongs to the creator's realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncRealm
open AsyncMachine Test262
open GeneratorMeta (World key)
open AsyncConstruct.Foreign (Sample bCtor bBase target put)

namespace Star
theorem branch {A B : Type} {s : Option A} {left right : A → Option B}
    (h : ∀ a, left a = right a) : (s >>= left) = (s >>= right) := by
  cases s with
  | none => rfl
  | some x => exact h x

end Star

namespace Ordinary
open AsyncFactory.Foreign (Note reflect)

def read (x : Sample) (i : Nat) (h : World) : Option Note := do
  let actual ← h.parent i
  let expected ← h.data bCtor (key "prototype")
  guard (actual = expected)
  pure ⟨x,actual,← h.has i (key "prototype")⟩

theorem event (s : World) (x : Sample) :
    transition reflect read s x = AsyncFactory.Foreign.trial s x := by
  rw [transition,AsyncFactory.Foreign.trial]
  apply Star.branch
  intro h
  apply Star.branch
  rintro ⟨i,u⟩
  dsimp only
  have assoc {A B C : Type} (v : Option A) (f : A → Option B) (g : B → Option C) :
      ((v >>= f) >>= g) = (v >>= fun x => f x >>= g) := by cases v <;> rfl
  unfold read
  repeat' (rw [assoc]; apply Star.branch; intro)
  rfl

abbrev plan := trials reflect read

theorem exact_run {s t : World} {xs : List Sample} {es : List Note} :
    Ends (plan xs) s es t ↔ AsyncFactory.Foreign.Runs s xs t es := by
  induction xs generalizing s es with
  | nil =>
    constructor
    · intro h; cases relation.mp h; exact .done
    · intro h; cases h; exact relation.mpr .done
  | cons x xs ih =>
    rw [plan,next]
    constructor
    · rintro ⟨e,u,tail,step,rest,rfl⟩
      exact .next ((event s x).symm.trans step) (ih.mp rest)
    · intro h
      cases h with
      | next step rest => exact ⟨_,_,_,(event s x).trans step,ih.mpr rest,rfl⟩
end Ordinary

namespace Star

open AsyncConstruct.Foreign (Snapshot Created)

def make (h : World) := AsyncConstruct.Foreign.reflect h []

def read (x : Sample) (made : Created) (h : World) : Option Snapshot := do
  let actual ← h.parent made.id
  let expected ← h.data bCtor (key "prototype")
  guard (actual = expected)
  let .object p ← h.data made.id (key "prototype") | none
  pure ⟨x,actual,← h.parent p⟩

theorem event (s : World) (x : Sample) :
    transition make read s x = AsyncConstruct.Foreign.trial s x := by
  rw [transition,AsyncConstruct.Foreign.trial]
  unfold make
  apply branch
  intro h
  apply branch
  rintro ⟨i,u⟩
  dsimp only
  have assoc {A B C : Type} (v : Option A) (f : A → Option B) (g : B → Option C) :
      ((v >>= f) >>= g) = (v >>= fun x => f x >>= g) := by cases v <;> rfl
  unfold read
  repeat' (rw [assoc]; apply branch; intro)
  rename_i value
  cases value <;> first | rfl | (rw [assoc]; apply branch; intro; rfl)

abbrev plan := trials make read

theorem exact_run {s t : World} {xs : List Sample} {es : List Snapshot} :
    Ends (plan xs) s es t ↔ AsyncConstruct.Foreign.Runs s xs t es := by
  induction xs generalizing s es with
  | nil =>
    constructor
    · intro h; cases relation.mp h; exact .done
    · intro h; cases h; exact relation.mpr .done
  | cons x xs ih =>
    rw [plan,next]
    constructor
    · rintro ⟨e,u,tail,step,rest,rfl⟩
      exact .next ((event s x).symm.trans step) (ih.mp rest)
    · intro h
      cases h with
      | next step rest => exact ⟨_,_,_,(event s x).trans step,ih.mpr rest,rfl⟩
end Star

end JsProof.JSCert.Registered.AsyncRealm
