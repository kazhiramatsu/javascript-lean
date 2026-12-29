import Test262TypedSliceCastRealm
import Test262TypedSetCopyWorld
import Test262TypedWindowCast
import ObjectTypedWindowRefresh

/-!
Use the omitted slice bounds, the eager constructor selection,
the resulting object validation and the post-construction source read
with one slot and capacity projection. A positive full span causes a
nonempty element loop even on an auto-length source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceCast
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory address)
open ByteConversions (Column atIndex)
open TypedSpecies (Input original sourceBuffer outputBuffer resultId customId)
open TypedArrayIndex (Prepared Snapshot)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedSpeciesDefault (fresh fresh_length)
open TypedArrays.Window (Request Span Invoked)
open TypedArrays.Transfer (Present)
open TypedSetCopy (slots load Pair)
open TypedArrays.Species (Produced)

def query : Request := ⟨.slice,.undef,.undef⟩
def allCells (n : Nat) : Span := ⟨0,n,false⟩

def ops (a : Witness) (k : Element) (n : Nat) : TypedArrays.Species.Ops TypedSpecies.State :=
  let b := fresh k n
  { TypedSpeciesDefault.returned customId (.size n) b allocate with
    slots:=fun _ => slots a b
    load:=fun _ => load a b }

variable {a b : Witness} {k : Element} {n : Nat} {p : Program}
  {f : Factory} {le : Bool} {mem : Bytes}

theorem validated {fields : TypedArrays.Slots} {current : TypedArrays.Observe}
    (present : Present fields current a n) :
    TypedArrays.validate fields current (.object a.id) = .normal a := by
  rw [TypedArrays.read_present present.slot,TypedArrays.witness,present.current]
  have live : a.outOfBounds = false := by
    cases hit : a.outOfBounds
    · rfl
    · have h := present.size
      rw [(TypedArrays.out_of_bounds hit).1] at h
      cases h
  change (if a.outOfBounds then _ else _) = _
  rw [live]
  rfl

theorem bounds (ready : Prepared p.sample k f le mem) :
    TypedArrays.Window.Prepared (TypedWindow.ops .absent) (original p k f) query
      TypedWindow.initial (.normal (allCells p.cells.length),TypedWindow.initial) := by
  apply (TypedWindow.evaluated ready).mp
  change some (Objects.Completion.normal (Span.mk (min p.cells.length 0) p.cells.length false),
    TypedWindow.initial) = _
  rw [Nat.min_eq_right (Nat.zero_le _)]
  rfl

theorem produced (same : big k = big a.view.element) (name : a.id = 0)
    (pair : Pair a (fresh k n) n n) :
    Produced (ops a k n) a (.size n) stored (.normal (fresh k n),returned) := by
  refine .normal (a:=customId) (t:=stored) ?_ (.normal (a:=.object resultId) (t:=returned) ?_ ?_)
  · change SpeciesConstructor.Selected TypedSpecies.selection stored a.id _
    rw [name]
    exact installed.selected
  · change (if customId = customId ∧ TypedArrays.Species.Arguments.size n = .size n
      then _ else _) = _
    rw [ite_eq_left ⟨rfl,rfl⟩]
    rfl
  · exact Prod.ext (TypedArrays.Species.validated.mpr
      ⟨validated pair.target,⟨⟨n,fresh_length _ _,Nat.le_refl _⟩,same⟩⟩) rfl

theorem invoked (same : big k = big a.view.element) (name : a.id = 0)
    (pair : Pair a (fresh k n) n n) (nonempty : 0 < n) :
    Invoked (ops a k n) a (allCells n) stored
      (.normal (.copy (fresh k n) a 0 n),returned) := by
  refine .normal (produced same name pair) ⟨?_,rfl⟩
  have eq : TypedArrays.Window.reload (load a (fresh k n)) a = a := by
    rw [TypedArrays.Window.reload,TypedArrays.witness,pair.source.current]
  have refetched : (TypedArrays.Window.reload (load a (fresh k n)) a).length = some n :=
    Eq.trans (congrArg Witness.length eq) pair.source.size
  have run := TypedArrays.Window.Refreshed.bytes (result:=fresh k n) (span:=allCells n)
    nonempty refetched
  change TypedArrays.Window.Refreshed _ _ _ _
      (.normal (.copy _ _ 0 (min n n - 0))) at run
  rw [eq,Nat.min_self] at run
  exact run
end JsProof.Test262.TypedSliceCast
