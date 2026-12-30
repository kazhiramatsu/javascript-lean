import Test262IntlSegmentsRead

/-!
All rejected calls fail before ToIntegerOrInfinity. The control call
on a valid object returns undefined for every boundary algorithm.
Each metadata profile checks the original value and mutation probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegments
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Segments (Boundary containing)
open GeneratorMeta (ascii)

def checkAction (helpers : Bool) : Action → Bool
  | .metadata a v w e c =>
    decide (helpers = true ∧ a.slot.descriptor = .data v w e c)
  | .iteratorName value => decide (helpers = false ∧ value = ascii "[Symbol.iterator]")
  | .typeName value | .branding value _ => decide (helpers = false ∧ value = ascii "function")

def verify (helpers : Bool) (p : Program) := Strings.allowed p.text && checkAction helpers p.action

def Observation (helpers : Bool) (text : Text) : Action → Prop
  | .metadata a v w e c =>
    helpers = true ∧ Probed a ∧ member.own a.slot.key = some (.data v w e c)
  | .iteratorName value =>
    helpers = false ∧ IntlConstruction.access ready iteratorId (key "name") (.primitive (.text value))
  | .typeName value =>
    helpers = false ∧ IntrinsicType.typeOf callable (.object containingId) = .primitive (.text value)
  | .branding value xs =>
    helpers = false ∧ IntrinsicType.typeOf callable (.object containingId) = .primitive (.text value) ∧
    (∀ x ∈ xs, Rejected text x) ∧
    ∀ locate : Boundary Unit, containing (storage text) current minusOne testing literalNumber locate =
      some (.normal Objects.Value.undef,testing)

structure Passed (helpers : Bool) (p : Program) : Prop where
  representable : Text.Representable p.text
  constructed : Created p.text
  assertions : Observation helpers p.text p.action

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,Strings.allowed_iff] at ok
  obtain ⟨valid,matched⟩ := ok
  have built := createdHere p.text
  refine ⟨valid,built,?_⟩
  cases p with
  | mk text a =>
    cases a with
    | metadata a v w e c =>
      obtain ⟨helper,eq⟩ := of_decide_eq_true matched
      exact ⟨helper,probed a,(probed a).own.trans (congrArg some eq)⟩
    | iteratorName value =>
      obtain ⟨helper,rfl⟩ := of_decide_eq_true matched
      exact ⟨helper,built.label⟩
    | typeName value =>
      obtain ⟨helper,rfl⟩ := of_decide_eq_true matched
      exact ⟨helper,built.callableMethod⟩
    | branding value xs =>
      obtain ⟨helper,rfl⟩ := of_decide_eq_true matched
      exact ⟨helper,built.callableMethod,fun x _ => rejected text x,genuine text⟩

end JsProof.Test262.IntlSegments
