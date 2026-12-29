import Test262TypedStaticCustomCall

/-!
Each allocation epoch starts with a live zero-filled view in one
factory. Within the epoch the second operation sees all committed
bytes of the first. A too-short result never changes its contents.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticCustom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)

open TypedArrayIndex (Snapshot region successive)
open TypedArraySetup (factories)
open DataViews (replay recorded)
open TypedStaticValues (State Memory Batch Source)

open TypedStaticStore (slots request record Valid Committed)

variable {family : Family} {short : Bool} {n : Nat} {e : Element}
  {f : Factory} {le : Bool} {start stop : History}

theorem short_no_write {c : Call} (ok : Completed c family n true e f le start stop) :
    start = stop ∧ n < c.input.size := by
  obtain ⟨z,ys,exec,bytes⟩ := ok
  have result := exec.done.2.2
  change n < c.input.size ∧ _ at result
  have writes := bytes.writes
  rw [result.2.2.2] at writes
  cases writes
  exact ⟨rfl,result.1⟩

theorem kept {c : Call} (ok : Completed c family n false e f le start stop)
    (pick : Encoding) {j : Nat} (later : c.input.size ≤ j) :
    (Snapshot.mk (record n e f) le (replay pick stop)).value j =
    (Snapshot.mk (record n e f) le (replay pick start)).value j := by
  obtain ⟨z,ys,exec,bytes⟩ := ok
  have result := exec.done.2.2
  change c.input.size ≤ n ∧ _ at result
  exact bytes.unchanged pick j (by rw [result.2.2.2];exact later)

def Epoch.good (task : Epoch) (family : Family) (short : Bool) : Bool :=
  decide (task.capacity ≤ 10) && check (task.first.batch family) short task.capacity &&
  match task.again with
  | none => short
  | some c => !short && check (c.batch family) false task.capacity

def Contents (task : Epoch) (family : Family) (short : Bool) (e : Element)
    (f : Factory) (le : Bool) :=
  ∃ first, Completed task.first family task.capacity short e f le [] first ∧
    Admits Update.word first ∧
    match task.again with
    | none => short = true
    | some c => short = false ∧ ∃ last,
      Completed c family task.capacity false e f le first last ∧ Admits Update.word last

structure Reused (task : Epoch) (family : Family) (short : Bool)
    (e : Element) (f : Factory) : Prop where
  allocated : TypedArraySetup.Built (request task.capacity) e f
  length : (record task.capacity e f).length = some task.capacity
  initial : ∀ le, TypedArrayIndex.Filled (record task.capacity e f) le 0
    (List.replicate task.capacity (TypedSpeciesDestination.zero e)) DataViews.zeros DataViews.zeros
  actions : ∀ le, Contents task family short e f le

theorem reused {task : Epoch} {flags : Features} (ok : task.good family short = true)
    (seen : e ∈ family.elements true) (selected : f ∈ factories .mutable flags) :
    Reused task family short e f := by
  rw [Epoch.good,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨small,run⟩,next⟩ := ok
  have bound := Nat.le_trans small (show 10 ≤ 4096 by decide)
  refine ⟨TypedArraySetup.built (TypedStaticStore.sized e bound) selected,
    TypedStaticStore.length bound e f,fun le => TypedSpeciesDestination.zero_filled _ le 0 _,
    fun le => ?_⟩
  have empty : Valid [] := fun _ h => by cases h
  obtain ⟨first,yes,valid⟩ := completed small run seen f le empty
  refine ⟨first,yes,DataViews.canonical valid,?_⟩
  cases again : task.again with
  | none => rw [again] at next;exact next
  | some c =>
    rw [again] at next
    obtain ⟨notShort,check⟩ := Bool.and_eq_true_iff.mp next
    obtain ⟨last,yes,valid⟩ := completed small check seen f le valid
    exact ⟨(by cases short <;> first | rfl | cases notShort),last,yes,DataViews.canonical valid⟩

def schedule (short : Bool) (flags : Features) :=
  if short then flags.factories else factories .mutable flags

theorem mutable {flags : Features} (supported : short = true → flags.immutable = false) :
    schedule short flags = factories .mutable flags := by
  cases short with
  | false => rfl
  | true =>
    obtain ⟨it,rab,imm⟩ := flags
    have no : imm = false := supported rfl
    cases no
    cases it <;> cases rab <;> rfl
end JsProof.Test262.TypedStaticCustom
