import Test262SmTypedSpeciesObserve
import Test262SmTypedSpeciesRead

/-!
Numeric bounds conversion, source setup, and the two invalid constructor branches. An empty slice must still perform constructor selection.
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

abbrev Exact (i : Nat) := truncate (.ofNat i) = .natural i

theorem bounds {i : Nat} (ok : Exact i) (e : Element) (n : Nat) :
    Prepared (TypedWindow.ops .absent) (src e n) (query i)
      TypedWindow.initial (.normal (sub n i),TypedWindow.initial) := by
  apply (converted e n i).mp
  change some (Objects.Completion.normal (TypedArrays.Window.Span.mk
    (ArrayEdit.relative n (truncate (.ofNat i))) n false),TypedWindow.initial) = _
  unfold Exact at ok
  rw [ok]
  rfl

def Slice.span (q : Slice) := sub q.count q.start

def Slice.approved (q : Slice) :=
  decide (truncate (.ofNat q.start) = .natural q.start ∧ q.count ≤ 10 ∧
    0 < q.span.count ∧ q.span.count = q.expected)

structure Bounded (q : Slice) : Prop where
  numeric : Exact q.start
  small : q.count ≤ 10
  positive : 0 < q.span.count
  length : q.span.count = q.expected

theorem bounded_iff {q : Slice} : q.approved = true ↔ Bounded q := by
  rw [Slice.approved,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.numeric,h.small,h.positive,h.length⟩⟩

theorem Slice.range (q : Slice) : q.span.first + q.span.count ≤ q.count :=
  Nat.le_of_eq (Nat.add_sub_of_le (Nat.min_le_left ..))

def InstalledFor (e : Element) (n i : Nat) (b : Binding) :=
  Created e n TypedArrayInstances.initial ∧
  Installed b ∧ TypedSpecies.Inherited ((Request.direct n).layout e .passthrough) .slice ∧
  TypedArrays.validate (TypedSpeciesDefault.expose (src e n))
    (fun _ => (src e n).capacity) (.object 0) = .normal (src e n) ∧
  Prepared (TypedWindow.ops .absent) (src e n) (query i)
      TypedWindow.initial (.normal (sub n i),TypedWindow.initial)

theorem before {i : Nat} (ok : Exact i) (e : Element) (n : Nat) (b : Binding) :
    InstalledFor e n i b :=
  ⟨allocate e n (Nat.le_refl _),installed _,TypedSpecies.lookup _ _,
    TypedSpeciesDefault.valid_result (r:=src e n) (length e n),bounds ok e n⟩

def Fault.approved (f : Fault) :=
  decide (truncate (.ofNat f.start) = .natural f.start)

def Raises (e : Element) (boxed : Bool) (f : Fault) :=
  let b := Binding.bad boxed f.message
  InstalledFor e 0 f.start b ∧ (sub 0 f.start).count = 0 ∧
    ∀ r : Witness, Invoked (ops b (src e 0) r (.size 0)) (src e 0) (sub 0 f.start)
      (assigned b) (.typeError,after b)

theorem raises (e : Element) (boxed : Bool) {f : Fault} (ok : f.approved = true) :
    Raises e boxed f :=
  ⟨before (of_decide_eq_true ok) _ _ _,rfl,fun _ =>
    Outcome.Follows.typeError (rejected rfl rfl)⟩

end JsProof.Test262.SmTypedSpecies
