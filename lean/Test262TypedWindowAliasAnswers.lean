import Test262TypedWindowAliasFrame

/-!
Link indexed reads to the array supplied to compareArray. Ordinary
property observations use the source after its assignment. Changes through
one view retain every unrelated byte-visible element of the other.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Filled region)
open TypedSetCopy (Contents)
open TypedArrays.Window (Method Request Span Bound)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedWindow (output op rebase post)
open TypedArraySetup (factories tracks)

structure Shared (a : Input) (q : Probe) (e : Element) (f : Factory)
    (le : Bool) (mem : Bytes) (x : Datum) (ys : Column) (y : Datum) (zs : Column) : Prop where
  buffer : (output (original a e f) (window a q f) q.method).view.buffer =
    (original a e f).view.buffer
  unchanged : (original a e f).view.buffer = sourceBuffer
  distinct : (output (original a e f) (window a q f) q.method).id ≠ (original a e f).id
  first : ys = (a.cells.set 1 x).drop 1
  second : zs = changes a.cells x y
  updates : Mutated (original a e f) (window a q f) le a.cells (finalStore a q e f mem) x y

def Answered (a : Input) (e : Element) (f : Factory) (le : Bool) (mem : Bytes)
    (q : Probe) : Prop :=
  let w := original a e f
  let dst := output w (window a q f) q.method
  let bytes := finalStore a q e f mem
  match q with
  | .property _ b => Own w le bytes (some (.fresh (num 42))) ∧ Own dst le bytes none ∧ b = false
  | .metadata xs => Metadata false ∧ Looked w le bytes xs
  | .shared x ys y zs => Shared a q e f le mem x ys y zs

variable {a : Input} {q : Probe} {e : Element} {f : Factory} {le : Bool} {mem : Bytes}

theorem answered (done : Executed a q e f le mem) (small : a.cells.length ≤ 10)
    (ok : q.check a.cells e = true) : Answered a e f le mem q := by
  cases q with
  | property m b =>
    have read := absent a e f le (finalStore a (.property m b) e f mem) m
      (window a (.property m b) f)
    rw [Probe.check,Bool.not_eq_true'] at ok
    exact ⟨read.1,read.2,ok⟩
  | metadata xs =>
    have eq : xs = a.cells := of_decide_eq_true ok
    cases eq
    have length := TypedSpecies.length done.prepared
    exact ⟨done.metadata,length,TypedRange.indexed length small done.source⟩
  | shared x ys y zs =>
    rw [Probe.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨xOK,yOK⟩,enough,first,second⟩ := ok
    exact ⟨rfl,rfl,done.created.2.1,first,second,
      mutations rfl (TypedSpecies.length done.prepared) done.size ⟨enough,small⟩
        done.source xOK yOK⟩
end JsProof.Test262.TypedWindowAlias
