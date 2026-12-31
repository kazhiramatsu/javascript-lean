import Test262SmTypedSpeciesWindow

/-!
For every pair of native numeric constructors retain identity, construction, receiver validation, bounds, revalidation, backing store effects and the deep comparison with an independent view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSpecies
open Objects
open Values (Datum Number Text)
open GeneratorMeta (V key num flag ascii unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (Arguments Produced big)
open ByteConversions (Column atIndex)
open TypedSpecies (Memory Changed call selection symbol customId sourceBuffer outputBuffer resultId)
open TypedSpeciesDefault (fresh fresh_length)
open SpeciesConstructor (Selected ctorKey)

open DataViews (Bytes zeros)
open TypedArrayIndex (Snapshot region Filled)
open SmTypedDense (blank Numeric)
open SmTypedSeries (cell)
open TypedArrays.Window (Span Copied clone)
open TypedSliceCast (Gets)
open TypedSetSameResize (OwnWrite exact)

open SmTypedShell (Ctor roster)
open TypedArrays.Window (Prepared Invoked)
open TypedSetCopy (Pair)
open TypedArrayInstances (Created allocate)
open ArraySearch (truncate)
open TypedArraySetup (Request)

structure Sliced (e k : Element) (b : Binding) (q : Slice) : Prop where
  begin : InstalledFor e q.count q.start b
  length : q.span.count = q.expected
  selected : b.choice = .normal b.ctor
  identity : b.alternate = true ↔ e ≠ k
  made : Created k q.span.count TypedArrayInstances.initial
  actual : Reads b
  intrinsic : TypedSliceCast.Lookup k
  current : Pair (src e q.count) (fresh k q.span.count) q.count q.span.count
  copied : Invoked (ops b (src e q.count) (fresh k q.span.count) (.size q.span.count))
    (src e q.count) q.span (assigned b)
    (.normal (.copy (fresh k q.span.count) (src e q.count) q.span.first q.span.count),ending b)
  expected : Created k q.expected TypedArrayInstances.initial
  distinct : (fresh k q.span.count).id ≠ (comparison k q.expected).id ∧
    (fresh k q.span.count).view.buffer ≠ (comparison k q.expected).view.buffer
  check : ∀ le, ∃ t, Delivered (src e q.count) (fresh k q.span.count) q.span le t ∧
    SmTypedReverse.Compared k ⟨fresh k q.span.count,le,t⟩
      ⟨comparison k q.expected,le,zeros⟩ (blank q.expected)

theorem success {e k : Element} {b : Binding} {q : Slice}
    (present : big e = false) (target : big k = false)
    (choice : b.choice = .normal b.ctor) (identity : b.alternate = true ↔ e ≠ k)
    (ok : q.approved = true) : Sliced e k b q := by
  have ready := bounded_iff.mp ok
  have pair := separate e k q.count q.span.count
  refine ⟨before ready.numeric _ _ _,ready.length,choice,identity,allocate _ _ (Nat.le_refl _),
    observed _,TypedSliceCast.lookup _,pair,
    invoked choice rfl pair (target.trans present.symm) (Nat.le_refl _) ready.positive,
    allocate _ _ (Nat.le_refl _),?_,?_⟩
  · rw [ready.length]
    exact no_alias _ _
  · intro le
    have srcOk : Numeric (src e q.count).view.element := SmTypedDense.numeric _ present
    have tgtOk : Numeric (fresh k q.span.count).view.element := SmTypedDense.numeric _ target
    obtain ⟨t,done⟩ := delivery (s:=q.span) srcOk tgtOk
      (show sourceBuffer ≠ outputBuffer by decide) pair.source.size pair.target.size
      ready.small q.range le
    have short := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) q.range) ready.small
    rw [ready.length] at short
    exact ⟨t,done,compared done tgtOk ready.length short⟩

def named (boxed : Bool) (e k : Element) := Binding.chosen boxed (decide (e = k))

theorem selection_exact (boxed : Bool) (e k : Element) :
    (named boxed e k).choice = .normal (named boxed e k).ctor ∧
    ((named boxed e k).alternate = true ↔ e ≠ k) := by
  by_cases eq : e = k
  · rw [named,decide_eq_true eq]
    exact ⟨rfl,⟨fun impossible => (by cases impossible),fun ne => False.elim (ne eq)⟩⟩
  rw [named,decide_eq_false eq]
  exact ⟨rfl,⟨fun _ => eq,fun _ => rfl⟩⟩

theorem chosen {e k : Element} {q : Slice} (boxed : Bool)
    (present : big e = false) (target : big k = false)
    (ok : q.approved = true) : Sliced e k (named boxed e k) q :=
  success present target (selection_exact ..).1 (selection_exact ..).2 ok

end JsProof.Test262.SmTypedSpecies
