import FlowKeyedResumeSlots
import FlowKeyedShapeSnapshot
import Test262KeyedResumeMetadata

/-!
The prototype tag and next's name and length are data properties.
Perform the appropriate read first and run the full property helper
against the resulting graph. The last heap is hidden by this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedResumeMetadataComposition
open Values Objects Flow.Linear KeyedResumeMetadata
open GeneratorMeta (V key repack guarded)
open KeyedIterator (State View nextId iterProto)
open KeyedTableComposition (expect)
open KeyedResume (initial tagKey)
open ObjectBox (World)
open KeyedGate (Trace)
variable {p : KeyedResumeMetadata.Program} {h : World} {strict : Bool}


def inspect (h : World) (p : KeyedResumeMetadata.Program) : Query.Op Unit :=
  let owner := iterProto p.brand
  match p.subject with
  | .tag expected =>
    (expect h owner tagKey (.primitive (.text expected))).bind fun _ =>
      KeyedShapeComposition.verify h owner tagKey p.probe
  | .nextField field =>
    (expect h owner (key "next") (.object (nextId p.brand))).bind fun _ =>
      KeyedShapeComposition.verify h (nextId p.brand) (.string field) p.probe

theorem inspect_iff : Query.eval (inspect h p) = some () ↔ Examined h p := by
  unfold inspect Examined
  dsimp only
  cases p.subject <;> dsimp only <;> rw [KeyedShapeComposition.bind_iff] <;>
    exact ⟨fun ⟨⟨⟩,a,b⟩ => ⟨KeyedProbe.expect_iff.mp a,KeyedShapeComposition.verify_iff.mp b⟩,
      fun ⟨a,b⟩ => ⟨(),KeyedProbe.expect_iff.mpr a,KeyedShapeComposition.verify_iff.mpr b⟩⟩

theorem examine_complete (ok : Examined h p) : examine h p = some () := by
  unfold examine Examined at *
  dsimp only at *
  cases pick : p.subject <;> rw [pick] at ok <;>
    exact repack (KeyedTable.verify_iff.mpr ok.1) (KeyedShapeComposition.verify_complete ok.2)

theorem inspect_eq (h : World) (p : KeyedResumeMetadata.Program) :
    Query.eval (inspect h p) = examine h p :=
  KeyedProbe.equal (inspect_iff.trans ⟨examine_complete,examined⟩)

def program (p : KeyedResumeMetadata.Program) : Query.Op Unit :=
  (isolate initial.data (KeyedTableComposition.constructPlan (.direct p.brand) .omit)).bind fun
    | (.object id,a) =>
      (isolate {initial with data := a} (KeyedResumeComposition.spawnPlan id p.form)).bind fun (i,b) =>
      fetch (Lineage.objectGet ObjectBox.realm b.data.heap (.object i)) fun
        | (.normal (.object proto),h) => insist (decide (proto = iterProto p.brand)) (inspect h p)
        | _ => .blocked "expected iterator prototype"
    | _ => .blocked "expected collection"

theorem program_eq (p : KeyedResumeMetadata.Program) :
    Query.eval (program p) = KeyedResumeMetadata.run p := by
  rw [program,Query.bind,Query.run,KeyedTableComposition.construct_eq,KeyedResumeMetadata.run]
  apply continue_eq
  rintro ⟨v,a⟩
  cases v with
  | object id =>
    dsimp only
    rw [Query.bind,Query.run,KeyedResumeComposition.spawn_eq]
    apply continue_eq
    rintro ⟨i,b⟩
    rw [Query.lookup]
    apply continue_eq
    rintro ⟨r,h⟩
    cases r with
    | normal val =>
      cases val with
      | object proto =>
        dsimp only
        rw [Query.test,inspect_eq]
      | _ => rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.KeyedResumeMetadataComposition
