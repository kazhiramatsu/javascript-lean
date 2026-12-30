import Test262IntlPluralDecimalRead
import Test262IntlLocaleRangeNumbers
import Test262NumericTextRules

/-!
Both Number literals are nearest to 1. Both string inputs lie strictly on the tested side of 1. Format the Number controls independently. Show exact category equality for every classifier and describe the old route's first discrepancy whenever the labels for 1 and 2 differ.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralDecimal
open Values Objects


open Intl.PluralDecimal
open Intl.Options (ascii)
open IntlLocaleRange (codec)
set_option maxHeartbeats 1300000

def code (n : Nat) := ascii (toString n)
def digits (n : Nat) : Intl.Round.Output := ⟨false,⟨code n,[]⟩⟩
def num (n : Nat) := Objects.Value.primitive (.number (.ofNat n))
def word (d : Direction) := Objects.Value.primitive (.text (ascii (input d)))

theorem ready (d : Direction) : Configured d := by
  apply configured
  cases d <;> kernel_rfl

theorem literal (d : Direction) : NumericText.Converts (ascii (input d)) (.ofNat 1) := by
  apply (NumericText.toNumber_iff _ _).mp
  cases d <;> kernel_rfl

theorem baseline (d : Direction) (current : Bool) (n : Nat)
    (allowed : n = 1 ∨ n = control d) :
    Produces d current codec (num n) (code n) := by
  have value : read current codec (num n) = some (code n) := by
    rcases allowed with rfl|rfl
    · cases current <;> kernel_rfl
    · cases d <;> cases current <;> kernel_rfl
  have printed : Intl.Round.format (settings d) (code n) = some (digits n) := by
    rcases allowed with rfl|rfl <;> cases d <;> kernel_rfl
  have ok := produced value printed
  have same : (digits n).code = code n := List.append_nil _
  rw [same] at ok
  exact ok

def target (current : Bool) (d : Direction) := if current then control d else 1

theorem fraction (d : Direction) (current : Bool) :
    Produces d current codec (word d) (code (target current d)) := by
  let text := if current then ascii (input d) else code 1
  have raw : read current codec (word d) = some text := by
    unfold text
    cases d <;> cases current <;> kernel_rfl
  have rounded : Intl.Round.format (settings d) text = some (digits (target current d)) := by
    unfold text
    cases d <;> cases current <;> kernel_rfl
  have ok := produced raw rounded
  have same : (digits (target current d)).code = code (target current d) := List.append_nil _
  rw [same] at ok
  exact ok

def Result (d : Direction) (current : Bool) (v : Objects.Value) (n : Nat) :=
  Produces d current codec v (code n)

def Both (d : Direction) (current : Bool) :=
  Result d current (num 1) 1 ∧ Result d current (word d) (target current d) ∧
    Result d current (num (control d)) (control d)

theorem calls (d : Direction) (current) : Both d current :=
  ⟨baseline d current 1 (.inl rfl),fraction d current,baseline d current _ (.inr rfl)⟩

def equal (d : Direction) (current : Bool) (i : ObjectId)
    (label : Text → Intl.MathRange.Category) (h : Heap Unit) (text : Bool) :=
  let invoke v := select d current codec (Intl.register (fun _ _ => false) i .plural) i v label h
  invoke (if text then word d else num 1) =
    invoke (num (if text then control d else 1))

theorem comparisons (d : Direction) (current : Bool) (i : ObjectId)
    (label : Text → Intl.MathRange.Category) (h : Heap Unit) :
    equal d current i label h false ∧ (equal d current i label h true ↔
      label (code (target current d)) = label (code (control d))) := by
  have slot : Intl.register (fun _ _ => false) i .plural i Intl.Service.plural.name = true :=
    Intl.initialized_here (fun _ _ => false) i .plural
  refine ⟨rfl,?_⟩
  change select _ _ _ _ _ (word d) _ _ = select _ _ _ _ _ (num (control d)) _ _ ↔ _
  rw [(fraction d current).2 _ _ slot label h,(baseline d current _ (.inr rfl)).2 _ _ slot label h]
  exact ⟨fun ok => by injection ok with pair; injection pair with answer; injection answer,fun ok => by rw [ok]⟩

def LiteralReady (d : Direction) :=
  NumericText.toNumber (ascii (input d)) = some (.ofNat 1) ∧
  ∀ x, NumericText.Converts (ascii (input d)) x → x = .ofNat 1

theorem source (d) : LiteralReady d :=
  ⟨(NumericText.toNumber_iff _ _).mpr (literal d),
   fun _ any => NumericText.Converts.unique any (literal d)⟩

def Verified (d : Direction) :=
  LiteralReady d ∧ Configured d ∧ NumericText.Converts (ascii (input d)) (.ofNat 1) ∧ (∀ current, Both d current) ∧
  ∀ i label h, (∀ text, equal d true i label h text) ∧ equal d false i label h false ∧
    (equal d false i label h true ↔ label (code 1) = label (code (control d)))

theorem all (d : Direction) : Verified d := by
  refine ⟨source d,ready d,literal d,calls d,?_⟩
  intro i label h
  have former := comparisons d false i label h
  refine ⟨?_,former⟩
  intro text
  cases text
  · rfl
  · exact (comparisons d true i label h).2.mpr rfl

theorem first_failure (distinct : label (code 1) ≠ label (code 2)) (i h) :
    equal .ceil false i label h false ∧ ¬ equal .ceil false i label h true :=
  ⟨rfl,fun ok => distinct ((comparisons .ceil false i label h).2.mp ok)⟩

def verify (p : Program) := decide (p = [.ceil,.floor])
def Passed (p : Program) := p = [.ceil,.floor] ∧ ∀ d ∈ p, Verified d

theorem verified {p} (ok : verify p = true) : Passed p :=
  ⟨of_decide_eq_true ok,fun d _ => all d⟩
end JsProof.Test262.IntlPluralDecimal
