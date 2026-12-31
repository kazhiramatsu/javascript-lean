import Test262SmTypedReverseBuffer

/-!
Connect the frozen roster and shell helper to a concrete write log. The wrapped copy advances the same memory used by the subsequent indexed operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedMapped
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedClone (ValuesFit)
open SmTypedAcross (Returned donorTag finishAs source)
open SmTypedShell (order)
open TypedColumn (Normalized Converts)
open DataViews (Update History Encoding Admits replay)
open TypedReverse (row)
open TypedSwaps (Cells)

open SmTypedAcross (Written)
open TypedColumn (Writes)

def slot (c : Ctor) (a : Arg) : Witness := { result c a with id:=targetId }

structure ReadyView (c : Ctor) (a : Arg) : Prop where
  member : c ∈ roster .any
  checked : Permitted a
  format : ValuesFit c.element (a.column c.element)
  geometry : Returned c (a.column c.element) donorTag (base c a)
  test : c.shared = true →
    HarnessSelf.equal (.object (result c a).view.buffer) (.object (donorTag+1)) = true

theorem ReadyView.length (view : ReadyView c a) :
    (slot c a).length = some (a.column c.element).length := by
  have g := view.geometry.size
  rw [Arg.length] at g ⊢
  exact g

theorem ReadyView.short (view : ReadyView c a) : (a.column c.element).length ≤ 10 :=
  Nat.le_trans (Nat.le_of_eq (a.length c.element)) view.checked.short

theorem approve (mem : c ∈ roster .any) (ok : Permitted a) : ReadyView c a := by
  have valid := ok.prepared mem
  have cells := valid.2
  obtain ⟨s,present⟩ := valid.1.writes false
  have attached := SmTypedAcross.attach (Nat.le_trans ok.short (by decide)) (ok.geometry c.element) donorTag
  refine ⟨mem,ok,cells,?_,?_⟩
  · refine ⟨SmTypedAcross.instantiated _,?_,SmTypedAcross.offset _ _,?_,?_,?_,?_,?_,?_⟩
    · rw [Arg.length]; exact SmTypedAcross.width (ok.geometry _) _
    · intro;rw [Arg.length]; exact attached
    · intro yes; rw [finishAs,yes]; rfl
    · rw [Arg.length]; exact SmTypedAcross.width (ok.geometry _) _
    · rw [Arg.length,finishAs];split
      · exact attached.length
      · exact present.size
    · unfold finishAs; split <;> rfl
    · intro le h read
      rw [Arg.length,finishAs]
      cases share : c.shared with
      | false => exact ⟨h,.plain rfl rfl read⟩
      | true =>
        let b := SmTypedAcross.view c.element a.raw.length donorTag
        obtain ⟨t,writes⟩ := TypedArrayIndex.fill (w:=b) cells.lane.1 le 0 h
        have apart : (base c a).view.buffer ≠ b.view.buffer :=
          show bufferId ≠ donorTag+1 by decide
        obtain ⟨indexed,kept⟩ := SmTypedClone.written apart read cells.lane.2 writes
        exact ⟨t,.wrapped rfl ⟨read,writes,indexed,apart,kept,SmTypedClone.observed writes⟩⟩
  · intro yes
    rw [result,finishAs,yes]; rfl

structure Born (c : Ctor) (a : Arg) (le : Bool) (s t : History) : Prop where
  built : Began c le a s
  prior : AtStart c a le s
  effect : SmTypedAcross.Result (base c a) (result c a) c.shared (a.column c.element) le
    (replay Update.word s) (replay Update.word t)
  finalCells : Cells (slot c a) le (a.column c.element).length (row (a.column c.element)) t

theorem ReadyView.born (view : ReadyView c a) (le : Bool) :
    ∃ s t, Born c a le s t := by
  obtain ⟨s,built,prior⟩ := start view.member view.checked le
  have observed := reads prior (DataViews.canonical prior.valid)
  refine ⟨s,?_⟩
  cases share : c.shared with
  | false =>
    have eq : result c a = base c a := by rw [result,finishAs,share]; rfl
    refine ⟨s,built,prior,.plain share eq.symm observed,?_⟩
    rw [slot,eq]
    exact prior.alias ⟨rfl,rfl,rfl⟩
  | true =>
    have eq : result c a = SmTypedAcross.view c.element a.raw.length donorTag := by
      rw [result,finishAs,share];rfl
    have fit : ValuesFit (result c a).view.element (a.column c.element) := by
      rw [eq];exact view.format
    have apart : (base c a).view.buffer ≠ (result c a).view.buffer := by
      rw [eq];exact (show bufferId ≠ donorTag+1 by decide)
    obtain ⟨t,logged⟩ := TypedColumn.Normalized.written (w:=result c a) fit.normalized le 0 s
    have fill := copies logged fit
    obtain ⟨indexed,kept⟩ := SmTypedClone.written apart observed fit.lane.2 fill
    have finalCells := TypedReverse.initialized prior.valid rfl logged
    exact ⟨t,built,prior,.wrapped share
      ⟨observed,fill,indexed,apart,kept,SmTypedClone.observed fill⟩,
      finalCells.alias ⟨rfl,rfl,rfl⟩⟩

end JsProof.Test262.SmTypedMapped
