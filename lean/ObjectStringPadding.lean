import ObjectStringBuild

/-! An oversized target with an empty filler is still a successful
no-op. A short target skips even a throwing fill conversion. The
separate resource check applies only after those decisions. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Build
open Values (Text)

inductive Padded (ops : Ops S) (budget : Nat) (side : Side) (s : Text) (size : Nat)
    (h : Heap S) : Option Value → Text → Heap S → List Event → Prop where
  | enough : size ≤ s.length → Padded ops budget side s size h x s h []
  | space : s.length < size → Fits budget size →
      Padded ops budget side s size h none (pad side s size [0x20]) h []
  | explicit : s.length < size → toText ops h x = some (.normal f,t) →
      (f = [] ∨ Fits budget size) →
      Padded ops budget side s size h (some x) (pad side s size f) t [.text x (.normal f)]

variable {S : Type} {ops : Ops S} {h t : Heap S} {side : Side}
    {budget size : Nat} {s f result : Text} {events : List Event}
    {filler : Option Value} {x e : Value}

theorem filled_iff :
    (filledWith budget side s size f).run ops h = some ⟨.value result,t,events⟩ ↔
    (f = [] ∨ Fits budget size) ∧ result = pad side s size f ∧ t = h ∧ events = [] := by
  constructor
  · intro ok
    rw [filledWith] at ok
    split at ok
    next empty =>
      cases ok
      rw [pad,ite_eq_left (Or.inr empty)]
      exact ⟨.inl empty,rfl,rfl,rfl⟩
    next =>
      split at ok
      next fits => cases ok;exact ⟨.inr fits,rfl,rfl,rfl⟩
      next => cases ok
  · rintro ⟨empty|small,rfl,rfl,rfl⟩
    · cases empty
      rw [empty_filler,pad,ite_eq_left (Or.inr rfl)];rfl
    · rw [padded _ _ _ small];rfl

theorem padding_iff :
    (padding budget side s size filler).run ops h = some ⟨.value result,t,events⟩ ↔
      Padded ops budget side s size h filler result t events := by
  constructor
  · intro ok
    unfold padding at ok
    split at ok
    next enough => cases ok;exact .enough enough
    next short =>
      have lt := Nat.lt_of_not_ge short
      cases filler with
      | none =>
        obtain ⟨empty|small,rfl,rfl,rfl⟩ := filled_iff.mp ok
        · cases empty
        · exact .space lt small
      | some x =>
        obtain ⟨f,u,rest,step,finish,rfl⟩ := step_iff.mp ok
        obtain ⟨valid,rfl,rfl,rfl⟩ := filled_iff.mp finish
        exact .explicit lt step valid
  · intro derivation
    cases derivation with
    | enough size => rw [no_fill_lookup _ _ _ size];rfl
    | space lt small =>
      unfold padding
      rw [ite_eq_right (Nat.not_le_of_gt lt)]
      exact filled_iff.mpr ⟨.inr small,rfl,rfl,rfl⟩
    | explicit lt call good =>
      unfold padding
      rw [ite_eq_right (Nat.not_le_of_gt lt)]
      exact step_iff.mpr ⟨_,_,[],call,filled_iff.mpr ⟨good,rfl,rfl,rfl⟩,rfl⟩

theorem Padded.representable (p : Padded ops budget side s size h filler result t events)
    (original : Text.Representable s) (bound : size ≤ ArraySearch.limit) :
    Text.Representable result := by
  cases p with
  | enough => exact original
  | space =>
    exact pad_representable _ original (Text.valid_singleton.mpr (by decide)) bound
  | explicit _ step _ =>
    exact pad_representable _ original (Strings.representable step).1 bound

theorem filler_failure (budget : Nat) (side : Side) (needed : s.length < size)
    (failed : toText ops h x = some (.throwValue e,t)) :
    (padding budget side s size (some x)).run ops h =
      some ⟨.throwValue e,t,[.text x (.throwValue e)]⟩ := by
  unfold padding
  rw [ite_eq_right (Nat.not_le_of_gt needed)]
  exact (Execution.thrown (r:=.text x) (coerce_iff.mp failed)).run

end JsProof.Objects.Strings.Build
