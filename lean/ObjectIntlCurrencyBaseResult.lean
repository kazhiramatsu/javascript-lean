import ObjectIntlCurrencyBaseConversion
import ObjectIntlCurrencyBaseTag

/-!
Currency style controls publication, never validation. Explicit toString uses the captured method or a primitive string receiver. Message concatenation completes before the callback used by assert.throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CurrencyBase
open Values (Text)
open NumberUnit (Input Executed upper)
open Options (ascii)
open Locales (text)

def request (c : Cell) (m : Bool) : Input := ⟨style m,some c.spelling,none⟩

def publication (c : Cell) (m : Bool) := if m then some (text (upper c.spelling)) else none

inductive Explicit (m : Bool) (prior : Log) : Cell → Text → Log → Prop where
  | builtin (s) : Explicit m prior (.direct s) s prior
  | own (c : Cell) (s) :
      Get reject (realm c m prior) 2 Conversion.toStringKey (.object 2) 2
        (.normal (.object 3),realm c m prior) →
      invoke c (realm c m prior) (.object 3) c.value [] =
        some (.normal (text s),after c m prior true) →
      Explicit m prior c s (prior ++ [.toString])

def stringResult (c : Cell) := decide (c.raw = text c.spelling)

theorem explicitCall {c} (ok : stringResult c = true) m pre :
    Explicit m pre c c.spelling (pre ++ c.events true) := by
  cases c with
  | direct => rw [Cell.events,List.append_nil]; exact .builtin _
  | object result =>
    cases result with
    | none => cases ok
    | some s => exact .own _ s (get_iff.mpr rfl) rfl

def supply (c : Cell) (m : Bool) (pre : Log) :=
  (after c m pre true).extra

structure Returned (c : Cell) (m : Bool) : Prop where
  conversion : ∀ pre, Converted c m pre
  result : Executed (request c m) .ready
  field : ResultField.Fresh "currency" (publication c m)
  expected : m = true → ∀ pre, Explicit m (supply c m pre) c c.spelling
    (supply c m pre ++ c.events true) ∧
    Strings.Casing.Transformed .upper c.spelling (upper c.spelling)
  absent : m = false → publication c m = none

structure Failed (c : Cell) (m : Bool) : Prop where
  message : ∀ pre, Converted c m pre
  conversion : ∀ pre, Converted c m (after c m pre false).extra
  result : Executed (request c m) .malformedCurrency
  earlier : (NumberUnit.run (request c m)).reads = ["style","currency"]

def Judge (valid : Bool) (c : Cell) (m : Bool) :=
  if valid then Returned c m else Failed c m

def check (valid : Bool) (c : Cell) :=
  NumberUnit.checkCode valid c.spelling && (!valid || stringResult c) &&
  NumberUnit.matchesVerdict (request c false) (if valid then .ready else .malformedCurrency)

theorem judged {valid c} (ok : check valid c = true) (m : Bool) : Judge valid c m := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  have yes := NumberUnit.code ok.1.1
  have checkOther := NumberUnit.executes ok.2
  have good : Strings.allowed c.spelling = true := by
    have use := ok.2
    rw [NumberUnit.matchesVerdict,Bool.and_eq_true,NumberUnit.eligible,Bool.and_eq_true] at use
    exact use.1.1
  cases valid with
  | false =>
    have bad : NumberUnit.run (request c m) = .malformedCurrency := by
      have use := ok.2
      rw [NumberUnit.matchesVerdict,Bool.and_eq_true,decide_eq_true_eq] at use
      cases m <;> exact use.2
    exact (show Failed c m from ⟨converted good m,fun _ => converted good m _,
      by cases m;exact checkOther;exact yes,by rw [bad];rfl⟩)
  | true =>
    have returns : stringResult c = true := ok.1.2
    have result : Executed (request c m) .ready := by
      cases m
      · exact checkOther
      · exact yes.1
    have fields := (result.input.observe rfl).currency
    refine (show Returned c m from ⟨converted good m,result,?_,fun _ _ =>
      ⟨explicitCall returns m _,yes.2.1⟩,?_⟩)
    · cases m <;> exact fields
    · intro no;rw [no];rfl

end JsProof.Objects.Intl.CurrencyBase
