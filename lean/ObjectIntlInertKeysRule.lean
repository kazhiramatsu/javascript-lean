import ObjectIntlCollatorIgnoredRecord
import ObjectIntlNumeralReadback

/-!
ECMA-402 §§9.2.7, 11.2.3, 16.2.3. Project a single Unicode extension
after removing extensions for locale matching. Payload canonicalization
of an irrelevant key is unrestricted. The nu values must survive
canonicalization and the data must not support the four spellings.
The first three are excluded by the service requirements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.InertKeys
open Values (Text)
open Options (ascii)
open CollatorIgnored (Probe validType)

def acceptable (p : Probe) :=
  validType p.value &&
    if p.key = ascii "nu" then
      LocaleOptions.listed ["native","traditio","finance","invalid"] p.value
    else decide (p.key = ascii "cu" ∨ p.key = ascii "tz")

def root (s : Text) := LocaleOptions.listed ["ja-JP","zh-Hans-CN","zh-Hant-TW"] s

def requested (locale : Text) (p : Probe) :=
  locale ++ (ascii "-u-" ++ (p.key ++ 45::p.value))

structure Keys where
  nu : Option Text := none
  ca : Option Text := none
  hc : Option Text := none

def look (p : Probe) (x : Text) (key : String) : Option Text :=
  if p.key = ascii key then some x else none

def relevant (date : Bool) (p : Probe) (x : Text) : Keys :=
  ⟨look p x "nu",if date then look p x "ca" else none,
   if date then look p x "hc" else none⟩

structure Data where
  matched : Text
  numbers : Numeral.Catalog
  native : numbers.supports (ascii "native") = false
  traditio : numbers.supports (ascii "traditio") = false
  finance : numbers.supports (ascii "finance") = false
  invalid : numbers.supports (ascii "invalid") = false

def exampleData (b : Text) : Data := ⟨b,Numeral.standard,rfl,rfl,rfl,rfl⟩

structure Selected where
  numbering : Numeral.ResultSlots
  calendar : Option Text
  hours : Option Text

def select (d : Data) (r : Keys) : Selected :=
  ⟨Numeral.resolve d.numbers ⟨d.matched,r.nu,none⟩,r.ca,r.hc⟩

theorem unrelated {p : Probe} (ok : acceptable p = true) :
    p.key ≠ ascii "ca" ∧ p.key ≠ ascii "hc" := by
  obtain ⟨k,v⟩ := p
  change k ≠ ascii "ca" ∧ k ≠ ascii "hc"
  refine ⟨?_,?_⟩ <;> intro eq <;> subst k <;>
    rw [acceptable,Bool.and_eq_true] at ok <;> cases ok.2

theorem unsupported {p : Probe} (ok : acceptable p = true) (d : Data)
    (key : p.key = ascii "nu") : d.numbers.supports p.value = false := by
  rw [acceptable,Bool.and_eq_true] at ok
  have known := ok.2
  rw [ite_eq_left key] at known
  simp only [LocaleOptions.listed,List.any_cons,List.any_nil,Bool.or_false,
    Bool.or_eq_true,decide_eq_true_eq] at known
  rcases known with alt | alt | alt | alt <;> rw [← alt]
  · exact d.native
  · exact d.traditio
  · exact d.finance
  · exact d.invalid

def Canonical (p : Probe) (x : Text) := p.key = ascii "nu" → p.value = x

theorem retained {p : Probe} (ok : acceptable p = true) (d : Data)
    {x : Text} (can : Canonical p x) (date : Bool) :
    select d (relevant date p x) = select d {} := by
  obtain ⟨ca,hc⟩ := unrelated ok
  unfold select
  unfold relevant look
  rw [ite_eq_right ca,ite_eq_right hc]
  by_cases nu : p.key = ascii "nu"
  · rw [ite_eq_left nu,← can nu]
    have miss := unsupported ok d nu
    have resolve : Numeral.resolve d.numbers ⟨d.matched,some p.value,none⟩ =
        Numeral.resolve d.numbers ⟨d.matched,none,none⟩ := by
      unfold Numeral.resolve Numeral.choose
      dsimp only
      rw [Numeral.stage,Numeral.stage,miss]
      rfl
    cases date <;> exact congrArg (fun n => Selected.mk n none none) resolve
  · rw [ite_eq_right nu]
    cases date <;> rfl

end JsProof.Objects.Intl.InertKeys
