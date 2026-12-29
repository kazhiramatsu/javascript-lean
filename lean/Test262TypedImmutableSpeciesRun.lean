import Test262TypedImmutableSpeciesFilter
import Test262TypedImmutableSpeciesSlice

/-!
Relate the event list to the actual pre-construction phase. A failed
result validation preserves the getter and constructor heap. No map
callback, copy loop or write from the retained list follows the error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot Filled)
open TypedImmutableGate (Converted Prepared column length full)
open DataViews (Bytes zeros)

open TypedArrays.Immutable.Create (Produced)
open TypedArrays.Species (Arguments)
open SpeciesConstructor (ctorKey)

def requesting : Method → Nat
  | .filter => 1
  | .map | .slice => 2

def expected : Method → List Event
  | .filter => [.visit 0,.visit 1,.holder,.species,.construct,.returned]
  | .map => [.holder,.species,.construct,.returned]
  | .slice => [.first,.last,.holder,.species,.construct,.returned]

inductive Before (a : Snapshot) : Method → State → Nat → Prop where
  | filter : TypedArrays.Callback.Traversal (plan a) (point {}) (plan a).loop.begin 0
      (filtered x y) →
      Before a .filter (collected x) (collected x).kept.length
  | map : (receiver a).length = some n → Before a .map {} n
  | slice : TypedArrays.Window.Prepared rangeOps (receiver a) query (point {})
      (.normal cut,point sliced) → Before a .slice sliced cut.count

def readableView (a : Snapshot) (f : Factory) :=
  let slots := fun i => if i = 0 then some (receiver a).view else none
  let load := fun _ => (receiver a).capacity
  let locked := fun _ => decide (f = .immutable)
  (TypedArrays.Immutable.check slots load locked .read (.object 0)).completion =
    some (.normal (receiver a))

theorem validated {a : Snapshot} (f : Factory) (size : (receiver a).length = some 2) :
    readableView a f := by
  have ok : (receiver a).outOfBounds = false := by
    cases found : (receiver a).outOfBounds with
    | false => rfl
    | true => rw [(TypedArrays.out_of_bounds found).1] at size;cases size
  unfold readableView
  dsimp only
  rw [TypedArrays.Immutable.read_agrees,TypedArrays.read_present (v:=(receiver a).view)
    (ite_eq_left rfl)]
  change some (if (receiver a).outOfBounds then _ else _ ) = _
  rw [ok];rfl

variable {p : Program} {e : Element} {le : Bool} {xs ys : Column}
  {a : Snapshot} {f : Factory} {w : World}

theorem phase (ready : Source e le xs f a) (size : xs.length = 2) (op : Method) :
    ∃ s, Before a op s (requesting op) ∧
      (finished (lookup s) (requesting op)).events = expected op := by
  have bound : (receiver a).length = some 2 := ready.size.trans (congrArg some size)
  cases op with
  | map => exact ⟨_,.map bound,rfl⟩
  | slice => exact ⟨_,.slice (converted bound),rfl⟩
  | filter =>
    match xs with
    | [x,y] => exact ⟨_,.filter (traversal ready),rfl⟩
    | [] | [_] | _::_::_::_ => cases size

structure Failed (op : Method) (a : Snapshot) (e : Element) (w : World) (m : Nat)
    (s t : State) : Prop where
  entered : Before a op s (requesting op)
  ordinary : TypedArrayIndex.Classified ctorKey .ordinary
  firstGetter : installed ctorKey 4
  secondGetter : installed symbol 5
  result : Produced (ops w e m) (fun _ => w.locked) .write (receiver a) (.size (requesting op))
    (point s) (.typeError,point t)
  size : t.request = some (requesting op)
  retained : t.kept = s.kept
  abort : ∀ next : Witness → Memory → Option (Outcome State V),
    Outcome.after (TypedArrays.Immutable.Create.run (ops w e m) (fun _ => w.locked) .write
      (receiver a) (.size (requesting op)) (point s)) next = some (.typeError,point t)

theorem failure (ready : Source e le xs f a) (size : xs.length = 2)
    (out : Prepared e le ys w) (op : Method) :
    ∃ s t, Failed op a e w ys.length s t ∧ t.events = expected op := by
  obtain ⟨s,started,events⟩ := phase ready size op
  have done := returned out s (requesting op) a
  exact ⟨_,_,⟨started,setup.1,setup.2.1,setup.2.2,done,rfl,rfl,
    TypedArrays.Immutable.Create.no_callback done⟩,events⟩
end JsProof.Test262.TypedImmutableSpecies
