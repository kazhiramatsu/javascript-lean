import Test262TypedMixedSetSeed
import Test262TypedSetSameResizeSeed
import ObjectTypedRegion

/-!
The second view aliases the first buffer from byte zero. Its two
elements fit even on byte-sized targets. Record the ordinary indexed
assignment through this view prior to taking the source snapshot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedMixedSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedStaticStore (record)
open TypedArrayStates (bufferId targetId)
open TypedSetGate.Id (typedSrc)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell converted region)
open TypedArrayResize (format)
open TypedSetCopy (Contents Pair)
open TypedSetTables (Initialized Supply Policy)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedSetSameResize (OwnWrite)

def other (e : Element) := TypedSetTables.Choice.otherFloat.choose e

def source (p : Input) (e : Element) : Witness :=
  ⟨typedSrc,⟨other e,bufferId,0,some 2⟩,.live (p.sample.length*e.bytes)⟩

def aliasInput (p : Input) (e : Element) (f : Factory) : TypedArrays.Region.Input Unit :=
  ⟨other e,bufferId,!TypedArraySetup.tracks f,fun s => (.ok 0,s),some (fun s => (.ok 2,s)),
    fun _ => .live (p.sample.length*e.bytes)⟩

def touched (p : Input) (e : Element) (le : Bool) :=
  (region (source p e) le 0).write (word (other e) p.assigned) (bytesOf p e le)

def permitted (p : Input) (e : Element) :=
  p.sample.all (exactCell e) && TypedSetSameResize.exact (other e) p.assigned

structure Aliased (p : Input) (e : Element) (f : Factory) : Prop where
  created : TypedArrays.Region.Constructed (aliasInput p e f) typedSrc () (.ok (source p e),())
  same : (source p e).view.buffer = (target p e f).view.buffer
  views : Pair (source p e) (target p e f) 2 p.sample.length
  different : (source p e).view.element ≠ (target p e f).view.element
  family : big (source p e).view.element = big (target p e f).view.element

variable {p : Input} {e : Element} {f : Factory} {le : Bool}

theorem aliases (ok : candidate p = true) (numeric : Family.numeric.contains e = true)
    (f : Factory) : Aliased p e f := by
  rw [candidate,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have count := ok.1.2.1
  have room : 0+2*(other e).bytes ≤ p.sample.length * e.bytes := by
    rw [count];cases e <;> decide
  have fits : (source p e).view.Fits (p.sample.length*e.bytes) :=
    (TypedArrays.fixed_iff rfl).mpr room
  have size : (source p e).length = some 2 := TypedArrays.live_length (i:=typedSrc) fits
  have limit : p.sample.length ≤ 4096 := by rw [count];decide
  refine ⟨?_,rfl,TypedSetCopy.pair (a:=source p e) (b:=target p e f)
    (show typedSrc ≠ targetId by decide) (fun _ => rfl) size
    (TypedStaticStore.length limit e f),?_,?_⟩
  · exact .aligned (start:=0) rfl (Nat.zero_mod _)
      (.supplied (conv:=fun s => (.ok 2,s)) rfl rfl (.success rfl (.explicit room)))
  · change other e ≠ e
    cases e <;> decide
  · change big (other e) = big e
    cases e <;> first | rfl | cases numeric

structure Assigned (p : Input) (e : Element) (le : Bool) : Prop where
  set : OwnWrite (source p e) le 0 p.assigned (bytesOf p e le) (touched p e le)
  read : (Snapshot.mk (source p e) le (touched p e le)).value 0 = .primitive p.assigned

theorem assigned (views : Aliased p e f) (allowed : permitted p e = true)
    (le : Bool) : Assigned p e le := by
  rw [permitted,Bool.and_eq_true,TypedSetSameResize.exact,Bool.and_eq_true,decide_eq_true_eq] at allowed
  obtain ⟨scalar,exactly⟩ := allowed.2
  obtain ⟨bits,nan,encode,decode⟩ := ByteConversions.compare_iff.mp exactly
  have computed : word (other e) p.assigned = bits := by rw [word,encode];rfl
  have filled : Filled (source p e) le 0 [p.assigned] (bytesOf p e le) (touched p e le) := by
    rw [touched,computed]
    exact .cons encode decode ((region (source p e) le 0).stores bits _) .nil
  refine ⟨?_,filled.read (j:=0) rfl⟩
  intro S hook call h
  rw [touched,computed]
  have key := TypedSearch.key_proof (show 0 < 10 by decide)
  apply TypedArrayWrite.indexed_iff.mpr
  exact ⟨_,key.canonical,.same rfl
    (.done (.scalar rfl scalar) (.hit (key.valid _ _ views.views.source.size (show 0 < 2 by decide)) encode))⟩
end JsProof.Test262.TypedMixedSet
