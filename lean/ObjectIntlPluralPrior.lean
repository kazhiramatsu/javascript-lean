import ObjectIntlPluralExact

/-!
ECMA-402 (2025) 17.3.3–4 used ToNumber. The invocation prefix stops at the category decision, or the first failing conversion. Neither integer coordinate can be a BigInt in this edition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PluralExact
open Values (Number)

abbrev Proceed (S A : Type) := Number → Option Number → Heap S → Option (Outcome S A)
variable {S A : Type} {ops : Strings.Ops S} {h : Heap S} {i : ObjectId} {slots : Slots}

def prior (slots : Slots) (ops : Strings.Ops S) (h : Heap S) (self x : Value)
    (second : Option Value) (next : Proceed S A) :=
  match second with
  | none => enter slots Service.plural.name self [x] h fun _ vs t =>
      Outcome.after (Strings.toNumber ops t (vs.headD .undef)) fun n u => next n none u
  | some y => enter slots Service.plural.name self [x,y] h fun _ vs t =>
      let (a,b) := Endpoints.pair vs
      if Endpoints.missing a b then some (.typeError,t)
      else Outcome.after (Strings.toNumber ops t a) fun m u =>
        Outcome.after (Strings.toNumber ops u b) fun n w => next m (some n) w

def Prior (slots : Slots) (i : ObjectId) (ops : Strings.Ops S) (h : Heap S) (n m : Nat) :=
  ∀ (A : Type) (k : Proceed S A),
    prior slots ops h (.object i) (big n) none k = some (.typeError,h) ∧
    prior slots ops h (.object i) (num n) (some (num m)) k = k (.ofNat n) (some (.ofNat m)) h ∧
    prior slots ops h (.object i) (big n) (some (big m)) k = some (.typeError,h) ∧
    prior slots ops h (.object i) (big n) (some (num m)) k = some (.typeError,h) ∧
    prior slots ops h (.object i) (num n) (some (big m)) k = some (.typeError,h)

theorem former (ready : slots i Service.plural.name = true) :
    Prior slots i ops h n m := by
  intro A k
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [prior,accepts ready] <;> rfl

end JsProof.Objects.Intl.PluralExact
