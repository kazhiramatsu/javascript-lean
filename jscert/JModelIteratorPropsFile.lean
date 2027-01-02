import JModelIteratorPropsWrite
import JModelIteratorPropsIdentity
import JModelIteratorPropsMetadata
import JModelIteratorPropsInspect
import JModelIteratorPropsDispose

/-!
The profile flags select the edition and property helper. All eight script forms run from the exact initial realm for that edition. Observations are projected only after the final instruction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClients
open Test262 Objects
open GeneratorMeta (V key flag Probe ascii)
open IteratorTrace (Cell Memory Response data root arrayProto)
open IteratorPlan (iterProto iterCtor staticRead)
open IteratorProps (Site realm)
open IteratorReceipt (result result_iff)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect store store_effect store_iff store_bind store_then
  store_read store_write store_fetch store_test update_eq insist fetch emit emit_effect)

def scriptCode : IteratorProps.Program → Code Memory Unit
  | .fromFn q => fromFn q
  | .method draft field q => metadata draft field q
  | .callable draft expected => callable draft expected
  | .identity xs => identity xs
  | .inspect site xs => inspect site xs
  | .write w => write w
  | .dispose expected => returned expected
  | .calls c => calls c

theorem code_eq (p : IteratorProps.Program) :
    result (scriptCode p) (realm p.draft) = p.run := by
  cases p with
  | fromFn => exact from_eq _
  | method => exact metadata_eq _ _ _
  | callable => exact callable_eq _ _
  | identity => exact identity_eq _
  | inspect => exact inspect_eq _ _
  | write w =>
    change result (write w) (realm false) = _
    rw [IteratorReceipt.saved,write_eq]
    rfl
  | dispose => exact returned_eq _
  | calls => exact calls_eq _

def Completed (draft helpers : Bool) (p : IteratorProps.Program) :=
  (p.draft = draft ∧ p.property = helpers) ∧
    ∃ t, Ends (scriptCode p) (realm draft) () t

variable {draft helpers strict : Bool} {p : IteratorProps.Program}

theorem completed_iff : Completed draft helpers p ↔ IteratorProps.Passed draft helpers p := by
  rw [Completed,IteratorProps.Passed,← IteratorProps.executed,← code_eq,result_iff]
  constructor
  · rintro ⟨⟨rfl,h⟩,ran⟩; exact ⟨⟨rfl,h⟩,ran⟩
  · rintro ⟨⟨rfl,h⟩,ran⟩; exact ⟨⟨rfl,h⟩,ran⟩

theorem accepted : p.accept draft helpers = true ↔ Completed draft helpers p :=
  IteratorProps.accepted.trans completed_iff.symm

theorem flags {d h : Bool} (one : Completed draft helpers p) (two : Completed d h p) :
    draft = d ∧ helpers = h :=
  ⟨one.1.1.symm.trans two.1.1,one.1.2.symm.trans two.1.2⟩

theorem unique {u t : Memory} (one : Ends (scriptCode p) (realm draft) () u)
    (two : Ends (scriptCode p) (realm draft) () t) : u = t :=
  (AsyncMachine.unique one two).2

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} :
    IteratorProps.Pass draft helpers strict src ↔
    Accepted sys w IteratorProps.lexAll IteratorProps.parse strict src (Completed draft helpers) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl completed_iff.symm)

end JsProof.JSCert.Registered.IteratorClients
