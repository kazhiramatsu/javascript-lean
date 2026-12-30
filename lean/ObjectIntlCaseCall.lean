import ObjectIntlCaseRun
import ObjectIntlCanonicalTag

/-!
TransformCase with a single alias-free explicit locale. The available
language set must include the three conditional mappings. An undefined
match for und selects und. Project the selected transformation into
the shared string receiver and completion semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Strings.SpecialCase
open Casing (Direction)
open Values (Text)
open Intl.Options (ascii)

def Language.tag (l : Language) := ascii l.name

def select (available : Language → Bool) (requested : Language) :=
  if available requested then requested else .undetermined

def HasMappings (available : Language → Bool) :=
  available .azeri = true ∧ available .turkish = true ∧ available .lithuanian = true

theorem selection {available} (ok : HasMappings available) (l : Language) :
    select available l = l := by
  cases l with
  | undetermined => rw [select];cases available .undetermined <;> rfl
  | azeri => exact ite_eq_left ok.1
  | turkish => exact ite_eq_left ok.2.1
  | lithuanian => exact ite_eq_left ok.2.2

theorem one (l : Language) :
    Intl.Language.parts l.tag = (l.tag,[]) ∧
    Intl.Language.Necessary l.tag ∧ Intl.Canonical.normalized l.tag = l.tag := by
  cases l <;> exact ⟨rfl,Intl.Canonical.envelope rfl,rfl⟩

def verify (l : Language) (d : Direction) (s result : Text) :=
  allowed s && decide (transform l d s = result) && decide (result.length ≤ 9007199254740991)

structure Direct (l : Language) (d : Direction) (s result : Text) : Prop where
  input : Text.Representable s
  mapping : Transformed l d s result
  output : Text.Representable result

variable {S : Type} {l : Language} {d : Direction} {s u : Text} {engine : Engine}

theorem verify_iff : verify l d s u = true ↔ Direct l d s u := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,allowed_iff,decide_eq_true_eq,
    transform_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.1.2.valid h.1.1.1,h.2⟩,
    fun h => ⟨⟨h.input,h.mapping⟩,h.output.2⟩⟩

def apply (available : Language → Bool) (engine : Engine) (l : Language)
    (d : Direction) (ops : Ops S) (h : Heap S) (v : Value) :=
  let chosen := select available l
  LocaleCase.execute ⟨chosen.name,engine chosen⟩ d ops h v

theorem Direct.runs (ok : Direct l d s u) (agree : Agrees engine l d s)
    {available} (supported : HasMappings available) (ops : Ops S) (h : Heap S) :
    apply available engine l d ops h (.primitive (.text s)) = some (.ok u,h) := by
  have cast : Coerced ops h (.primitive (.text s)) .string ops.codec.asText (.normal s,h) :=
    .value (Conversion.Exotic.run_iff.mp rfl) (by
      change (if allowed s then some (Completion.normal s) else none) = _
      exact ite_eq_left (allowed_iff.mpr ok.input))
  have beginCall := Entrance.run_iff.mpr (Entrance.Ran.receiver rfl cast .plain)
  unfold apply LocaleCase.execute Entrance.execute
  dsimp only
  rw [selection supported,beginCall]
  change (if (engine l d s).length ≤ 9007199254740991 then some ((Except.ok (engine l d s) : Except Entrance.Failure Text),h) else none) = _
  rw [hosted ok.mapping engine agree,ite_eq_left ok.output.2]

end JsProof.Objects.Strings.SpecialCase
