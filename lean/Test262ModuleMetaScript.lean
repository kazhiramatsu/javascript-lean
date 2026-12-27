import TestNegativeImportRead
import TestNegativeControl
import Test262ModuleMetaTerms

/-!
Connect eval to the Script restrictions for import.meta and declarations. An incomplete
tokenization or an unsupported argument never supplies a SyntaxError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open Values

open Negative.Imports

-- Eval parses a Script. Direct eval in a module inherits strictness,
-- whereas indirect eval starts with the ordinary Script goal.
def rejectsMeta (strict : Bool) (code : Text) : Bool :=
  code.all (· < 128) && match recognize (code.map Char.ofNat) with
    | some site => decide (site.selector = ["meta"]) && decide (violation strict site = some .phase)
    | none => false

theorem rejectsMeta_scanned {strict code} (h : rejectsMeta strict code = true) :
    ∃ ts site, Scanned (code.map Char.ofNat) ts ∧ isolate ts = some site ∧
      site.selector = ["meta"] ∧ ¬ Permitted strict site := by
  unfold rejectsMeta at h
  obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp h
  cases seen : recognize (code.map Char.ofNat) with
  | none => rw [seen] at h; cases h
  | some site =>
    rw [seen] at h
    obtain ⟨ts,tokens,isolated⟩ := recognize_scanned seen
    obtain ⟨name,denied⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨ts,site,tokens,isolated,of_decide_eq_true name,?_⟩
    intro accepted
    have rejected : violation strict site = some .phase := of_decide_eq_true denied
    rw [violation_iff.mpr accepted] at rejected
    cases rejected

-- The same grammar rule excludes static ImportDeclaration and
-- ExportDeclaration. A dynamic import call has no such observation.
def rejectsDeclaration (strict : Bool) (code : Text) : Bool :=
  code.all (· < 128) && match Negative.ControlErrors.scan 160 (code.map Char.ofNat) with
    | some ts =>
      match Negative.ControlErrors.firstFailure strict (Negative.ControlErrors.scopeFacts ts) with
      | some (.restricted .module false) => true
      | _ => false
    | none => false

def DeclarationError (strict : Bool) (code : Text) : Prop :=
  ∃ ts, Negative.ControlErrors.Scanned (code.map Char.ofNat) ts ∧
    .restricted .module false ∈ Negative.ControlErrors.scopeFacts ts ∧
    ¬ Negative.ControlErrors.Allowed strict (.restricted .module false)

theorem rejectsDeclaration_scanned {strict code} (h : rejectsDeclaration strict code = true) :
    DeclarationError strict code := by
  unfold rejectsDeclaration at h
  obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp h
  cases seen : Negative.ControlErrors.scan 160 (code.map Char.ofNat) with
  | none => rw [seen] at h; cases h
  | some ts =>
    rw [seen] at h
    refine ⟨ts,Negative.ControlErrors.scan_sound seen,Negative.ControlErrors.failure ?_⟩
    change (match Negative.ControlErrors.firstFailure strict (Negative.ControlErrors.scopeFacts ts) with
      | some (.restricted .module false) => true
      | _ => false) = true at h
    split at h
    · assumption
    · cases h

def rejectsScript (direct : Bool) (code : Text) :=
  rejectsMeta direct code || rejectsDeclaration direct code

def ScriptError (direct : Bool) (code : Text) : Prop :=
  (∃ ts site, Scanned (code.map Char.ofNat) ts ∧ isolate ts = some site ∧
    site.selector = ["meta"] ∧ ¬ Permitted direct site) ∨ DeclarationError direct code

theorem rejectsScript_sound {direct code} (h : rejectsScript direct code = true) :
    ScriptError direct code := by
  cases m : rejectsMeta direct code with
  | true => exact Or.inl (rejectsMeta_scanned m)
  | false =>
    rw [rejectsScript,m] at h
    exact Or.inr (rejectsDeclaration_scanned h)

end JsProof.Test262.ModuleMeta
