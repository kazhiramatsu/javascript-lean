import Test262TypedSetTablesRun
import Test262TypedSetStoreReceiver
import Test262TypedCallbackLengthDescriptor

/-!
A fully typed set with omitted offset. Same-kind calls preserve bits.
The different-kind path always accepts the decoded scalar. The observable
property heap and all method hooks are arbitrary. No user-level access can
be needed on the path from RequireInternalSlot to a successful copy.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlots
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
open TypedSetTables (recode writeOne active)
open TypedSetStore (State Hooks Edits Concrete Representative)
open TypedArrays.Transfer (raw_step)
open TypedArrayFamily (parentNode holderNode)
open Properties (Applied Fields)
open TypedCallbackLength (ownBase)

inductive Decoded : Bool → V → Prop where
  | number (x : Number) : Decoded false (.primitive (.number x))
  | integer (x : Int) : Decoded true (.primitive (.big x))

theorem decoded (e : Element) (word : Nat) : Decoded (big e) ((format e).decode word) := by
  cases e <;> constructor

theorem Decoded.primitive {k : Bool} {x : V} (d : Decoded k x) :
    ∃ v, x = .primitive v ∧ Decoded k (.primitive v) := by
  cases d <;> exact ⟨_,rfl,by constructor⟩

theorem encodable (e : Element) (x : Datum) (value : Decoded (big e) (.primitive x)) :
    ∃ word, (format e).encode (converted e x) = some word := by
  cases e <;> cases value <;> exact ⟨_,rfl⟩

variable {a b : Witness} {n m : Nat} {h : Heap Bytes} {le : Bool}

theorem total_copy (same : big a.view.element = big b.view.element)
    (le : Bool) (src : Bytes) (n i j : Nat) (now : Bytes) :
    ∃ out, recode a b le src i j n now = some out := by
  induction n generalizing i j now with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    let snap := Snapshot.mk a le (active a b src now)
    have input : Decoded (big b.view.element) (snap.value i) := same ▸ decoded a.view.element _
    obtain ⟨v,seen,kind⟩ := input.primitive
    obtain ⟨w,next⟩ := encodable _ _ kind
    obtain ⟨out,ok⟩ := ih (i+1) (j+1) ((region b le j).write w.1 now)
    refine ⟨out,?_⟩
    rw [recode,show (Snapshot.mk a le (active a b src now)).value i = _ from seen]
    change (writeOne b le j v now).bind _ = _
    rw [writeOne,next]
    exact ok

def configured (a b : Witness) (le : Bool) (hooks : Calls Bytes) : Ops Bytes :=
  let machine := if a.view.element = b.view.element
    then rawOps (TypedSetCopy.slots a b) (TypedSetCopy.load a b)
    else TypedSetTables.ops a b le
  {machine with calls:=hooks}

structure Silent (a b : Witness) (le : Bool) (h t : Bytes) (n m : Nat) : Prop where
  fit : Pair a b n m
  dispatch : ∀ nodes hooks,
    Runs (remote a b .undef) (configured a b le hooks) ⟨nodes,h⟩ .start
      ⟨.result,.normal,⟨nodes,t⟩⟩
  bits : a.view.element = b.view.element → Copied a b 0 n m h t
  numeric : a.view.element ≠ b.view.element → recode a b le h 0 0 n h = some t

theorem silent (pair : Pair a b n m) (same : big a.view.element = big b.view.element)
    (fits : n ≤ m) (le : Bool) (bytes : Bytes) :
    ∃ last, Silent a b le bytes last n m := by
  have offset : ArraySearch.truncate .nan = .natural 0 := rfl
  by_cases equal : a.view.element = b.view.element
  · refine ⟨rawCopy a b 0 bytes,pair,?_,fun _ =>
      TypedArrays.Transfer.copied equal pair.source.size pair.target.size
        ((Nat.zero_add _).symm ▸ fits) bytes,fun diff => False.elim (diff equal)⟩
    intro nodes hooks
    rw [configured,ite_eq_left equal]
    exact typed_success pair.target.object rfl offset pair.target.inspect pair.source.object
      pair.source.inspect fits same (raw_step pair.source pair.target equal ⟨nodes,bytes⟩)
  obtain ⟨out,ok⟩ := total_copy same le bytes n 0 0 bytes
  refine ⟨out,pair,?_,fun eq => False.elim (equal eq),fun _ => ok⟩
  intro nodes hooks
  rw [configured,ite_eq_right equal]
  refine typed_success pair.target.object rfl offset pair.target.inspect pair.source.object
    pair.source.inspect fits same ?_
  change (TypedSetTables.ops a b le).copy ⟨nodes,bytes⟩ b.id 0 a.id n = _
  rw [TypedSetTables.ops]
  dsimp only
  have yes : b.id = b.id ∧ a.id = a.id ∧ a.view.element ≠ b.view.element := ⟨rfl,rfl,equal⟩
  rw [guard,ite_eq_left yes]
  change (recode a b le bytes 0 0 n bytes).bind _ = _
  rw [ok];rfl
end JsProof.Test262.TypedSetSlots
