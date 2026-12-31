import Test262SmTypedCloneInput

/-!
Construct via internal slots in the target realm. The source's array spread and byte writes imply the postcondition for each byte order and every admitted encoding. Each preserves the frozen helper order including duplicates of display names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedClone
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)


open TypedCtorCopy (Visible visible complete LengthRead)
open TypedArrays.Copy (Route plan)
open TypedArrayFamily (address)
open SpeciesConstructor (ctorKey)

def TypedPrototype (src e : Element) :=
  ∀ call : Calls Unit, Get call (complete src e) (address .prototype e) ctorKey
    (.object (address .prototype e)) 1 (.normal (.object (address .constructor e)),complete src e)

theorem typed (src e : Element) : TypedPrototype src e := by
  have holder : (TypedCtorNew.parent e).node (address .prototype e) = some (TypedCtorNew.root e) :=
    Heap.node_setNode (show TypedCtorNew.raw.node (address .prototype e) = some {} from
      by cases e <;> rfl) _
  have inherited := Heap.allocate_preserves
    (Heap.allocate_preserves holder (TypedCtorNew.fresh src)) (TypedCtorNew.fresh e)
  exact fun _ => ⟨_,.own inherited (TypedArrayFamily.own_key e .prototype (.named "constructor")),
    .data (w:=true) (e:=false) (c:=true)⟩

structure Shape (w : Witness) (e : Element) (n : Nat) : Prop where
  initialized : Initialized e (.copy w) (geometry n)
  returned : Route.reply e destination (plan w e) = .normal (target e n destination)
  receiver : (target e n destination).id ≠ w.id
  buffer : (target e n destination).view.buffer ≠ w.view.buffer
  length : (target e n destination).length = some n
  width : (target e n destination).byteLength = n*e.bytes
  getters : LengthRead e n
  typed : TypedPrototype w.view.element e

theorem shape {w e n} (len : w.length = some n) (same : big w.view.element = big e)
    (fresh : w.id ≠ destination) (apart : w.view.buffer ≠ destination+1) :
    Shape w e n := by
  have init : Initialized e (.copy w) (geometry n) := .copied len same
  obtain ⟨run,live⟩ := TypedArrays.Copy.returned init destination
  refine ⟨init,run,Ne.symm fresh,Ne.symm apart,live,?_,TypedCtorCopy.measured _ _,typed _ _⟩
  rw [Witness.byteLength,live];rfl

def Preserved (w : Witness) (e : Element) (xs : Payload) :=
  ∀ le h, Holds w le h 0 xs → ∃ t,
    BytesPost w e xs le h t ∧ Visible w.view.element e xs.length le t

structure FromCells (src e : Element) (xs : Payload) : Prop where
  prepared : SmTypedInput.Prepared src xs xs
  shape : Shape (record src xs) e xs.length
  payload : Preserved (record src xs) e xs

theorem constructed {xs g g' a b} (ok : Accepted xs)
    (source : a ∈ roster g) (destinationKind : b ∈ roster g') :
    FromCells a.element b.element xs := by
  obtain ⟨es,numA⟩ := numeric source
  obtain ⟨ds,numB⟩ := numeric destinationKind
  have prepared := ok.prepared es
  obtain ⟨_,built⟩ := prepared.writes false
  have apart : (record a.element xs).view.buffer ≠ destination+1 :=
    (by decide : TypedArrayStates.bufferId ≠ destination+1)
  have made : Shape (record a.element xs) b.element xs.length :=
    shape built.size (numA.trans numB.symm)
      (by decide : TypedArrayStates.targetId ≠ destination) apart
  refine ⟨prepared,made,?_⟩
  intro le h cells
  obtain ⟨t,copied⟩ := bytes made.initialized apart cells (ok.every _ ds).lane
  exact ⟨t,copied,visible _ _ _ _ _⟩

theorem FromCells.contents {src e xs} (ok : FromCells src e xs) (le : Bool) :
    ∃ log, TypedColumn.Built false xs xs src .passthrough le log ∧
      DataViews.Admits DataViews.Update.word log ∧ ∀ pick, DataViews.Admits pick log →
        ∃ t, BytesPost (record src xs) e xs le (DataViews.replay pick log) t ∧
          Visible src e xs.length le t := by
  obtain ⟨log,built,fixed,view⟩ := reads ok.prepared le
  exact ⟨log,built,fixed,fun pick h => ok.payload le _ (view pick h)⟩

def Each (g : Group) (p : Ctor → Prop) :=
  Integrity.Holds .frozen (SmTypedShell.frozen g) ∧
  SmTypedShell.Loop g (fun c a b => SmTypedShell.Bound c ∧ p c ∧ b = a+1) (0:Nat)
    (roster g).length

theorem each_iff {g p} : Each g p ↔ ∀ c ∈ roster g, p c := by
  constructor
  · intro each c hit
    obtain ⟨_,_,_,ok,_⟩ := each.2.each hit
    exact ok
  · intro all
    refine ⟨SmTypedShell.readonly g,SmTypedShell.loop_iff.mpr ?_⟩
    generalize roster g = xs at all ⊢
    suffices ∀ k : Nat, SmTypedLoop.Visits
        (fun c a b => SmTypedShell.Bound c ∧ p c ∧ b = a+1) xs k (k+xs.length) by
      have zero := this 0
      rw [Nat.zero_add] at zero
      exact zero
    induction xs with
    | nil => exact fun _ => .done
    | cons c xs ih =>
      intro k
      rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
      exact .more ⟨SmTypedShell.bound c,all _ (.head _),rfl⟩
        (ih (fun x mem => all x (.tail _ mem)) _)

end JsProof.Test262.SmTypedClone
