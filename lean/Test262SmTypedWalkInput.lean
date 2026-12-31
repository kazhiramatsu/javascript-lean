import Test262SmTypedAcrossBytes
import Test262SmTypedOffsetRead
import Test262SmTypedPoisonBufferRun
import Test262TypedIterCoreRun

/-!
The shell constructs local and foreign typed views from either fresh zeroed storage or a dense array literal. Ordinary constructor allocation and the indexed copy into a shared backing block are separate operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWalk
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
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open Indexed (Kind)

inductive Input where
  | direct (length : Nat)
  | literal (items : List Nat)
  deriving Lean.ToExpr

def Input.size : Input → Nat
  | .direct n => n
  | .literal ns => ns.length

def Input.values : Input → Column
  | .direct n => blank n
  | .literal ns => ns.map cell

theorem Input.length (a : Input) : a.values.length = a.size := by
  cases a with
  | direct n => exact SmTypedDense.size n
  | literal ns => exact List.length_map _

def checkInput (a : Input) := decide (a.size ≤ 10) && SmTypedOffset.widths a.size &&
  SmTypedClone.accepts a.values

structure Checked (a : Input) : Prop where
  size : a.size ≤ 10
  slots : ∀ e, Fits e a.values.length
  exact : Accepted a.values

theorem input_iff : checkInput a = true ↔ Checked a := by
  rw [checkInput,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    SmTypedOffset.widths_iff,SmTypedClone.accepts_iff]
  have slots : (∀ e, Fits e a.size) ↔ ∀ e, Fits e a.values.length := by rw [a.length]
  rw [slots]
  exact ⟨fun x => ⟨x.1.1,x.1.2,x.2⟩,fun x => ⟨⟨x.size,x.slots⟩,x.exact⟩⟩

def peer (c : Ctor) : Ctor := ⟨c.element,false⟩

theorem mapped {α β : Type} (f : α → β) {x : α} {xs : List α} (hit : x ∈ xs) :
    f x ∈ xs.map f := by
  induction hit with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem peer_mem (member : c ∈ roster .any) : peer c ∈ roster .any :=
  List.mem_append.mpr (.inl (mapped (fun e => Ctor.mk e false) (numeric member).1))

inductive Allocated (e : Element) (le : Bool) : Input → Bytes → Prop
  | direct : SmTypedSet.Built e n → Allocated e le (.direct n) DataViews.zeros
  | literal {ns : List Nat} {log : DataViews.History} {pick : DataViews.Encoding} :
      SmTypedInput.Prepared e (ns.map cell) (ns.map cell) →
      TypedColumn.Built false (ns.map cell) (ns.map cell) e .passthrough le log →
      DataViews.Admits pick log →
      Allocated e le (.literal ns) (DataViews.replay pick log)

theorem prepared (mem : c ∈ roster .any) (ok : Checked a) (le : Bool) :
    ∃ h, Allocated c.element le a h ∧ Holds (record c.element a.values) le h 0 a.values := by
  cases a with
  | direct n =>
    have small := ok.exact.small
    rw [Input.values,SmTypedDense.size] at small
    refine ⟨DataViews.zeros,.direct (SmTypedSet.built _ small),?_⟩
    intro i x hit
    rw [SmTypedDense.found hit,TypedCtorCopy.readAt,SmTypedDense.zero_read]
    exact (SmTypedDense.numeric c.element (numeric mem).2).decode
  | literal ns =>
    have prior := ok.exact.prepared (numeric mem).1
    obtain ⟨_,built,yes,all⟩ := SmTypedClone.reads prior le
    exact ⟨_,.literal prior built yes,all _ yes⟩

structure Created (c : Ctor) (a : Input) : Prop where
  contents : Checked a
  returned : SmTypedAcross.Returned c a.values SmTypedAcross.donorTag (record c.element a.values)
  creates : ∀ le, ∃ h, Allocated c.element le a h ∧ Holds (record c.element a.values) le h 0 a.values
  helper : c.shared = true → HarnessSelf.equal (.object (source c a.values).view.buffer)
    (.object (SmTypedAcross.donorTag+1)) = true

theorem created (mem : c ∈ roster .any) (ok : Checked a) : Created c a := by
  obtain ⟨_,built⟩ := (ok.exact.prepared (numeric mem).1).writes false
  have returned := SmTypedAcross.returned ok.exact mem (ok.slots _) built.size rfl
    (show bufferId ≠ SmTypedAcross.donorTag+1 by decide)
  refine ⟨ok,returned,prepared mem ok,?_⟩
  intro shared
  exact (HarnessSelf.same_iff ..).mpr (congrArg Value.object (returned.attach shared))

structure Backed (c : Ctor) (a : Input) (le : Bool) (h t : Bytes) : Prop where
  before : Allocated c.element le a h
  effect : SmTypedAcross.Result (record c.element a.values)
    (source c a.values) c.shared a.values le h t
  stored : Holds (source c a.values) le t 0 a.values

theorem Created.backed (made : Created c a) (le : Bool) :
    ∃ h t, Backed c a le h t := by
  obtain ⟨h,built,read⟩ := made.creates le
  obtain ⟨t,copied⟩ := made.returned.bytes _ _ read
  exact ⟨h,t,built,copied,copied.contents.1⟩

end JsProof.Test262.SmTypedWalk
