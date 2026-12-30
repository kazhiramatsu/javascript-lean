import ObjectIntlNumericAbruptRequest

/-!
Each rejecting step derives from an existing constructor operation. Digit requests read the trailing options before checking significant-digit bounds. Only a missing currency uses TypeError among the option rows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumericAbrupt
set_option exponentiation.threshold 4096
open Options (ascii)
open TestString (Selected)
open Digits.Access (Walk)

def stop := Digits.Access.schedule (.error .significant)
def input : Digits.Input := {last:=some .negInfinity}
def realm (b : BadOption) : Heap Unit := ⟨[{},b.bag],()⟩

inductive Rejects : Service → Request → Error → Prop where
  | locales {b : BadLocale} : Locales.Fails b.subject e.locale → Rejects site (.locale b) e
  | choice {k : TestString.Site} {x} {b : BadOption} :
      k.owner = site → TestString.bag k x = b.bag →
      Selected k x .rangeError → Rejects site (.options b) .range
  | missing : NumberUnit.Executed ⟨.money,none,none⟩ .noCurrency →
      Rejects .number (.options .missing) .type
  | malformed : NumberUnit.Executed ⟨.money,some code,none⟩ .malformedCurrency →
      Rejects .number (.options .money) .range
  | digits : (∀ call, Walk call (realm .significant) 1 BadOption.significant.bag stop) →
      Digits.Access.Read BadOption.significant.bag input →
      Digits.Evaluated input .decimal (.error .significant) →
      Digits.Reason.significant.typeError = false →
      Rejects .number (.options .significant) .range

inductive Every {α : Type} (P : α → Prop) : List α → Prop where
  | done : Every P []
  | next : P x → Every P xs → Every P (x::xs)

theorem negative :
    Rejects .number (.options .significant) .range :=
  .digits (fun call => Digits.Access.walk call rfl rfl (Digits.Access.plain _) _)
    (Digits.Access.interpreted rfl) (Digits.evaluated rfl) rfl

theorem choice {k : TestString.Site} {x b} {s : Service} (owner : k.owner = s)
    (bag : TestString.bag k x = BadOption.bag b)
    (ok : TestString.usable x = true)
    (bad : TestString.decideOption k x = .rangeError) : Rejects s (.options b) .range :=
  .choice owner bag (bad ▸ TestString.selected k ok)

theorem numbers : Every (fun b => Rejects .number (.options b) (Request.options b).error)
    (optionRows .number) :=
  .next (choice (k:=.locale .number) (x:=.null) rfl rfl rfl rfl)
  (.next (choice (k:=.style) (x:=.text (ascii "invalid")) rfl rfl rfl rfl)
  (.next (.missing (NumberUnit.executes rfl))
  (.next (.malformed (NumberUnit.executes rfl))
  (.next negative .done))))

theorem collator : Every (fun b => Rejects .collator (.options b) (Request.options b).error)
    (optionRows .collator) :=
  .next (choice (k:=.locale .collator) (x:=.null) rfl rfl rfl rfl)
  (.next (choice (k:=.usage) (x:=.text (ascii "invalid")) rfl rfl rfl rfl)
  (.next (choice (k:=.sensitivity) (x:=.text (ascii "invalid")) rfl rfl rfl rfl) .done))

theorem Every.map {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → β} {xs}
    (all : Every P xs) (step : ∀ x, P x → Q (f x)) : Every Q (xs.map f) := by
  induction all with
  | done => exact .done
  | next yes _ ih => exact .next (step _ yes) ih

theorem rejects (f : Family) :
    Every (fun r => Rejects f.owner r r.error) (schedule f) := by
  refine .next (.locales (failed .null))
    (.next (.locales (failed .nan)) (.next (.locales (failed .short))
    (.next (.locales (failed .underscore)) ?_)))
  cases f with
  | number | bigint => exact numbers.map (f:=Request.options) (fun _ yes => yes)
  | string => exact collator.map (f:=Request.options) (fun _ yes => yes)

end JsProof.Objects.Intl.NumericAbrupt
