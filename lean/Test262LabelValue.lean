import Test262LabelValueScope
import NumberPrecision

/-!
The expression statement completes with the exact integer. Even a strict-mode directive never displaces a non-empty result. Every heap and incoming label set have the same normal completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LabelValue
open GeneratorMeta (V num)
open Values (Number)
open TryFlow (Result)

def act (p : Program) {S : Type} : TryFlow.LabelledAction S V :=
  TryFlow.withLabel p.name (fun _ => TryFlow.value (num p.value))

theorem evaluated (p : Program) {S : Type} (labels : List String) (s : S) :
    act p labels s = some (.normal (some (num p.value)),s) :=
  TryFlow.labelled_iff.mpr ⟨_,rfl,.normal⟩

theorem prefix_value (p : Program) (prefixValue : V) {S : Type}
    (labels : List String) (s : S) :
    (act p labels s).map (TryFlow.restore prefixValue) = some (.normal (some (num p.value)),s) := by
  rw [evaluated]
  rfl

def supports : Family → Bool → Prop
  | .awaiting,_ => True
  | .yielding,strict => strict = false

def check (family : Family) (p : Program) : Bool :=
  decide (p.name = family.name) && (decide (p.value ≤ 2^53) &&
    decide (act p [] () = some (.normal (some (num p.value)),())))

def Observed (family : Family) (p : Program) : Prop :=
  p.name = family.name ∧ p.value ≤ 2^53 ∧
  (∀ strict, supports family strict → Allowed {strict} p) ∧
  (Number.ofNat p.value).finiteUnits = some (false,p.value * 2^1074) ∧
  ∀ {S : Type} (labels : List String) (s : S),
    act p labels s = some (.normal (some (num p.value)),s)

theorem check_iff {family p} : check family p = true ↔ Observed family p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨name,small,_⟩
    refine ⟨name,small,?_,Number.natural_exact small,fun _ s => evaluated p _ s⟩
    intro strict good
    obtain ⟨n,e,v⟩ := p
    change n = family.name at name
    subst n
    cases family with
    | awaiting => exact script_await strict e v
    | yielding => exact (script_yield strict e v).mpr good
  · rintro ⟨name,small,_,_,run⟩
    exact ⟨name,small,run [] ()⟩

theorem scan_label {src ts name p}
    (tokens : lex src = .ok ts) (parsed : parse name ts = some p) :
    ∃ c cs tail, Negative.Header.trim (bytes src) = c::cs ∧
      Negative.Names.readName c cs = some (⟨name,p.escaped⟩,tail) ∧
      Runtime.Lex.Scanned false false tail.rest ts.body := by
  obtain ⟨c,cs,tail,trim,read,rest⟩ := scanned tokens
  obtain ⟨hit,same,escaped⟩ := named parsed
  rw [← same,hit,← escaped] at read
  exact ⟨c,cs,tail,trim,read,rest⟩

end JsProof.Test262.LabelValue
