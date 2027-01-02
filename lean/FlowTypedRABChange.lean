import FlowTypedResizeBlock
import FlowTypedRABCell

/-! A host resize and an indexed fill are disjoint transitions.
Each fill writes at the current element width and carries the updated
logical cell and the resulting bytes into the next iteration. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAccess
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open IteratorResizeEdit (Memory memory fromValue base)
open ForOf.Resize (scalar conversion load)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V}

open DataViewFlow (Trace)
open TypedResizeComposition (adjust adjust_iff)
open IteratorStable (Mutation Rule Write setCell)

def Fill (e : Element) (le : Bool) (rule : Rule) :
    Nat → Nat → Buffer → Block → Block → Prop
  | _,0,_,b,d => b = d
  | i,n+1,s,b,d => ∃ bytes,
      TypedStorage.Cell (span e s.size) (format e) le i (conversion e (rule.value i))
        (.primitive (scalar e (rule.value i))) b.data bytes ∧
      Fill e le rule (i+1) n (setCell s i (rule.value i)) (extent e s.size bytes) d

theorem fill_iff {rule : Rule} :
    Fill e le rule i n s b d ↔ IteratorStable.Writes e le rule i n s b d := by
  induction n generalizing i s b with
  | zero =>
    rw [Fill]
    constructor
    · rintro rfl; exact .done
    · intro z; cases z; rfl
  | succ n ih =>
    rw [Fill]
    constructor
    · rintro ⟨_,first,next⟩
      exact .put (TypedStorage.cell_iff.mp first) (ih.mp next)
    · intro z
      cases z with
      | put first next => exact ⟨_,TypedStorage.cell_iff.mpr first,ih.mpr next⟩

def Changed (e : Element) (le : Bool) (s : Buffer) (b : Block) : Mutation → Block → Prop
  | .resize n,d => Trace (adjust 0 (n*e.bytes) true) b true d
  | .fill w,d => Fill e le w.rule w.start (w.size s) s b d

theorem changed_iff {cmd : Mutation} :
    Changed e le s b cmd d ↔ IteratorStable.Changed e le s b cmd d := by
  cases cmd with
  | resize =>
    rw [Changed,adjust_iff]
    exact ⟨fun z => .resize z,fun z => by cases z with | resize q => exact q⟩
  | fill =>
    rw [Changed,fill_iff]
    exact ⟨fun z => .fill z,fun z => by cases z with | fill q => exact q⟩

end JsProof.Test262.ResizeAccess
