import Test262IntlDurationDigitalPairs
import ObjectIntlDurationLatin

/-!
Check every constructor in source order, including unreferenced instances. Each call resolves to a named instance and discharges an exact text assertion with local English pattern data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationDigital
open Values Objects


open Intl.Duration Intl.Duration.Render
open IntlDurationPattern (valid invoked Invoked direct)
open IntlDurationStyles (Success object Bag)

def options (cfg : Config) : Bag :=
  some (("style",Styles.text "digital")::match cfg with
    | .digital => []
    | .autoHours => [("hoursDisplay",Styles.text "auto")]
    | .unspecified => [("fractionalDigits",.undef)]
    | .digits n => [("fractionalDigits",.primitive (.number (.ofNat n)))])

def slots (cfg : Config) : Option Styles.Slots :=
  match Styles.resolve (object (options cfg)) false with
  | some ⟨_,.ok s⟩ => some s
  | _ => none

theorem constructed {cfg s} (ok : slots cfg = some s) : Success .en (options cfg) false s := by
  rw [slots] at ok
  cases eq : Styles.resolve (object (options cfg)) false with
  | none => rw [eq] at ok;cases ok
  | some a =>
    obtain ⟨ks,r⟩ := a
    rw [eq] at ok
    cases r with
    | error => cases ok
    | ok a => cases ok;exact IntlDurationStyles.success .en eq rfl

def check (env : Table Config) (r : Request) :=
  match lookup env r.format >>= slots with
  | some s => valid r.input && Latin.check Latin.english colon s (direct r.input) r.expected
  | none => false

structure Called (env : Table Config) (r : Request) : Prop where
  find : ∃ cfg s, lookup env r.format = some cfg ∧ slots cfg = some s ∧
    Success .en (options cfg) false s ∧ Invoked false r.input ∧
    Latin.Formatted Latin.english colon s (direct r.input) r.expected

theorem called {env r} (ok : check env r = true) : Called env r := by
  rw [check] at ok
  cases h : lookup env r.format >>= slots with
  | none => rw [h] at ok;cases ok
  | some s =>
    rw [h] at ok
    obtain ⟨cfg,found,got⟩ := Assign.bind_some_iff.mp h
    rw [Bool.and_eq_true] at ok
    exact ⟨cfg,s,found,got,constructed got,invoked ok.1 false,Latin.formatted ok.2⟩

def verify (p : Program) :=
  decide (0 < p.requests.length ∧ p.requests.length ≤ Arrays.maxLength) &&
    p.formatters.all (fun f => (slots f.2).isSome) &&
    p.requests.all (check p.formatters)

structure Passed (p : Program) : Prop where
  live : 0 < p.requests.length
  constructors : ∀ f ∈ p.formatters, ∃ s, slots f.2 = some s ∧ Success .en (options f.2) false s
  loop : p.loop = true → Iterated p.requests
  results : ∀ r ∈ p.requests, Called p.formatters r

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  have bounds := of_decide_eq_true ok.1.1
  refine ⟨bounds.1,?_,fun _ => iterated bounds.2,?_⟩
  · intro f member
    have found := (Values.checked_all _ _).mp ok.1.2 f member
    cases h : slots f.2 with
    | none => rw [h] at found;cases found
    | some a => exact ⟨a,rfl,constructed h⟩
  · exact fun r member => called ((Values.checked_all _ _).mp ok.2 r member)

end JsProof.Test262.IntlDurationDigital
