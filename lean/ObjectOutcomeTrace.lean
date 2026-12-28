import ObjectModel

/-! Sequence partial ECMAScript operations across arbitrary result
types. Only normal completion enters the continuation. A thrown value
or a type error carries the exact heap at abrupt completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Outcome
variable {S A B : Type}

def after (first : Option (Outcome S A)) (run : A → Heap S → Option (Outcome S B)) :=
  first.bind fun out => out.bind run

inductive Follows (first : Outcome S A → Prop) (next : A → Heap S → Outcome S B → Prop) :
    Outcome S B → Prop where
  | typeError : first (.typeError,t) → Follows first next (.typeError,t)
  | thrown : first (.throwValue e,t) → Follows first next (.throwValue e,t)
  | normal : first (.normal a,t) → next a t result → Follows first next result

theorem after_iff {first : Option (Outcome S A)} {run : A → Heap S → Option (Outcome S B)}
    {start : Outcome S A → Prop} {next : A → Heap S → Outcome S B → Prop} {out : Outcome S B}
    (initial : ∀ x, first = some x ↔ start x)
    (step : ∀ a h, run a h = some out ↔ next a h out) :
    after first run = some out ↔ Follows start next out := by
  constructor
  · intro ok
    cases hit : first with
    | none => rw [hit] at ok;cases ok
    | some pair =>
      obtain ⟨result,t⟩ := pair
      rw [hit] at ok
      cases result with
      | typeError => cases ok;exact .typeError ((initial _).mp hit)
      | throwValue => cases ok;exact .thrown ((initial _).mp hit)
      | normal a => exact .normal ((initial _).mp hit) ((step a t).mp ok)
  · intro proof
    cases proof with
    | typeError hit | thrown hit => rw [(initial _).mpr hit];rfl
    | normal hit rest => rw [(initial _).mpr hit];exact (step _ _).mpr rest

def Then (first : Option (Outcome S A)) :=
  Follows (B := B) (fun out => first = some out)

theorem then_iff {first : Option (Outcome S A)} {run : A → Heap S → Option (Outcome S B)}
    {next : A → Heap S → Outcome S B → Prop} {out : Outcome S B}
    (step : ∀ a h, run a h = some out ↔ next a h out) :
    after first run = some out ↔ Then first next out :=
  after_iff (fun _ => Iff.rfl) step

theorem abort {first : Option (Outcome S A)} (hit : first = some (.throwValue e,t))
    (run : A → Heap S → Option (Outcome S B)) :
    after first run = some (.throwValue e,t) := by rw [hit];rfl

theorem error {first : Option (Outcome S A)} (hit : first = some (.typeError,t))
    (run : A → Heap S → Option (Outcome S B)) :
    after first run = some (.typeError,t) := by rw [hit];rfl

end JsProof.Objects.Outcome
