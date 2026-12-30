import Test262IntlDisplayRead
import Test262IntlDisplayRealm
import ObjectIntlRecordRead
import ObjectIntlRows

/-!
Each visible instance is checked after initialization using the
actual selected fields. The scope of the callback argument used by
the two diagnostic template literals matches the inner forEach.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplay
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Options (every Each each)
open Objects.Intl.Options.Record (Bag Initialized accepted accepts)
open Objects.Intl.Options.Range (ops codec direct)

def properties (p : Program) (kind : Option V) (v : V) : Bag :=
  match kind with
  | some t => [(p.name,v),("type",t)]
  | none =>
    if p.service = .display ∧ p.name ≠ "type" then [(p.name,v),("type",str "language")]
    else [(p.name,v)]

def convertible (v : V) : Bool :=
  match codec.asText v with
  | some (.normal _) => true
  | _ => false

theorem converted {v : V} (ok : convertible v = true) :
    ∃ t, ∀ h : Store, Objects.Strings.Coerced ops h v .string codec.asText (.normal t,h) := by
  unfold convertible at ok
  split at ok
  next t outcome => exact ⟨t,fun _ => direct outcome⟩
  next => cases ok

def valid (p : Program) (kind : Option V) (v : V) :=
  convertible v && accepts p.service (properties p kind v)

structure Success (p : Program) (kind : Option V) (v : V) : Prop where
  arguments : ∃ results, Initialized p.service (properties p kind v) results
  object : Instance p.service
  template : ∃ t, ∀ h : Store, Objects.Strings.Coerced ops h v .string codec.asText (.normal t,h)

def inner (p : Program) (kind : V) := every p.values (valid p (some kind))
def tested (p : Program) : Option (List V) → Bool
  | none => every p.values (valid p none)
  | some ts => every ts (inner p)

def visits (p : Program) (kind : Option V) := Each p.values (valid p kind) (Success p kind)
def Visited (p : Program) : Option (List V) → Prop
  | none => visits p none
  | some ts => Each ts (inner p) (fun t => visits p (some t))

theorem visits_all {p kind} (used : Instance p.service)
    (ok : every p.values (valid p kind) = true) : visits p kind := by
  refine each ok ?_
  intro v proof
  rw [valid,Bool.and_eq_true] at proof
  exact ⟨accepted proof.2,used,converted proof.1⟩

def verify (p : Program) := available p.service && tested p p.types
def Passed (p : Program) := Visited p p.types

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  have used := instanceOf ok.1
  have valid := ok.2
  unfold Passed
  cases e : p.types with
  | none =>
    rw [e] at valid
    exact visits_all used valid
  | some ts =>
    rw [e,tested] at valid
    exact each valid (fun _ row => visits_all used row)

end JsProof.Test262.IntlDisplay
