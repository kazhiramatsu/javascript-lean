import ObjectIntlCollatorKeysRead
import ObjectIntlLocaleNumerals

/-!
Handle either availability of the German phonebook collation.
The failure alternative for an absent keyword is the null co entry,
exposed as "default". The names standard and search are reserved by
§10.2.3. Only absence of "invalid" depends on host collation data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorKeys
open Values (Text)
open Options (field ascii)
open LocaleNumerals (index index_in_bounds)
open Numeral (Pick)

inductive Keyword where
  | omitted | phone | invalid | standard | search
  deriving Repr, Lean.ToExpr, DecidableEq

def Keyword.ext : Keyword → Option Text
  | .omitted => none
  | .phone => some (ascii "phonebk")
  | .invalid => some (ascii "invalid")
  | .standard => some (ascii "standard")
  | .search => some (ascii "search")

def german := ascii "de-DE"

structure Probe where
  key : Keyword
  usage : Option Usage
  expected : List Text
  expectUsage : Text
  deriving Repr, Lean.ToExpr

def Probe.mode (p : Probe) := p.usage.getD .sort

def Probe.available (p : Probe) (d : Data) : Prop :=
  p.key = .invalid → (d.co p.mode german).supports (ascii "invalid") = false

def Probe.actual (p : Probe) (d : Data) :=
  d.result p.mode german .co p.key.ext none

def Probe.accepts (p : Probe) :=
  (index (ascii "default") p.expected).isSome &&
    (p.key != .phone || (index (ascii "phonebk") p.expected).isSome) &&
    decide (p.mode.label = p.expectUsage)

theorem possible (d : Data) (m : Usage) (k : Keyword)
    (extra : k = .invalid → (d.co m german).supports (ascii "invalid") = false) :
    (d.result m german .co k.ext none).value = .string (ascii "default") ∨
    (k = .phone ∧ (d.result m german .co k.ext none).value = .string (ascii "phonebk")) := by
  have unavailable : ∀ x, (d.co m german).supports x = false →
      (d.result m german .co (some x) none).value = .string (ascii "default") := by
    intro x no
    unfold Data.co at no
    change present .co (Numeral.stage (d.rows m (d.best german) .co) (some x)).system = _
    rw [Numeral.stage,no]
    change present .co (d.rows m (d.best german) .co).defaultSystem = _
    rw [d.null]; rfl
  cases k with
  | omitted =>
    left
    rw [Keyword.ext,plain]
  | invalid => exact .inl (unavailable _ (extra rfl))
  | search => exact .inl (unavailable _ (d.search _ _))
  | standard => exact .inl (unavailable _ (d.standard _ _))
  | phone =>
    cases active : (d.co m german).supports (ascii "phonebk") with
    | false => exact .inl (unavailable _ active)
    | true =>
      refine .inr ⟨rfl,?_⟩
      unfold Data.co at active
      change present .co (Numeral.stage (d.rows m (d.best german) .co)
        (some (ascii "phonebk"))).system = _
      rw [Numeral.stage,active];rfl

def report (t : Text) (p : Probe) :=
  Options.Record.result t [("usage",p.mode.label)]

def Verified (p : Probe) (d : Data) :=
  p.mode.label = p.expectUsage ∧
  (∀ h f, Readback h f .co (p.actual d)) ∧
  (∀ h, Read h (report (p.actual d).locale p) (field "usage") (Locales.text p.expectUsage)) ∧
  ∃ v i, (p.actual d).value = .string v ∧
    index v p.expected = some i ∧ i < p.expected.length ∧
    LocaleNumerals.slot p.expected i = some v

theorem verified {p : Probe} (ok : p.accepts = true) {d} (hyp : p.available d) :
    Verified p d := by
  rw [Probe.accepts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.2,fun _ _ => readback _ _ _ _,?_,?_⟩
  · intro h
    rw [← ok.2]
    exact fetch h (Object.own_put _ _ _)
  · have mem : ∃ v, (p.actual d).value = .string v ∧ (index v p.expected).isSome = true := by
      rcases possible d p.mode p.key hyp with yes | ⟨phone,yes⟩
      · exact ⟨_,yes,ok.1.1⟩
      · have extra := ok.1.2
        rw [phone] at extra
        exact ⟨_,yes,extra⟩
    obtain ⟨v,found,yn⟩ := mem
    cases eq : index v p.expected with
    | none => rw [eq] at yn;contradiction
    | some i => exact ⟨_,i,found,eq,index_in_bounds eq⟩

end JsProof.Objects.Intl.CollatorKeys
