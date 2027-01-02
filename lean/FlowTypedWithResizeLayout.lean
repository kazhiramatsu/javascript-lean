import FlowTypedReplacementHooks
import FlowTypedWithCopy
import FlowTypedRegionConversions
import FlowTypedResizeBlock
import Test262TypedWithResize

/-! Size changes act on bytes. Record the typed view before and after
resizing, including zero-filled extensions and preserved prefixes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResizeComposition
open TypedWithResize
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes Admits Update replay)
open TypedArrayStates (targetId bufferId target)
open TypedTracking (Shape snap layout witness)
open TypedSetGate (isBig)
open GeneratorMeta (V)
open Flow.Linear (Code effect require)
open Flow.TypedRanges (Decision)
open DataViewFlow (Trace)
variable {a : TypedWithResize.Profile} {p : TypedWithResize.Program} {q : Decision}
  {e : Element} {le : Bool} {mem : Bytes} {log : Objects.DataViews.History}
open TypedTracking (init Transition Origin)
open TypedResizeComposition (adjust adjust_iff)
open TypedRegionComposition (construct construct_iff)
open TypedColumnPlans (writes writes_iff)
variable {s : TypedTracking.Shape}

def view (e : Element) :=
  construct (init e) targetId ⟨.done (.ok 0),none⟩

theorem view_iff {n : Nat} : Trace (view e) n (.ok (witness e n)) n ↔
    Objects.TypedArrays.Region.Constructed (init e) targetId n (.ok (witness e n),n) :=
  construct_iff ⟨fun _ => rfl,True.intro⟩

def Seeded (s : TypedTracking.Shape) (e : Element) (le : Bool) (log : Objects.DataViews.History) :=
  match s.seed with
  | none => log = []
  | some xs => Trace (writes (witness e s.count) le 0 xs) [] xs log

theorem seeded_iff : Seeded s e le log ↔
    match s.seed with
    | none => log = []
    | some xs => TypedColumn.Writes (witness e s.count) le 0 xs xs [] log := by
  unfold Seeded
  cases s.seed with
  | none => exact Iff.rfl
  | some _ => exact writes_iff

def Originated (s : TypedTracking.Shape) (e : Element) (le : Bool) (log : Objects.DataViews.History) :=
  s.fits ∧ Trace (view e) s.count (.ok (witness e s.count)) s.count ∧
    Seeded s e le log ∧
    (∀ i, i < s.count → TypedSearch.KeyProof i ∧
      TypedArrayIndex.Valid (witness e s.count) (.ofNat i) i) ∧
    Admits Update.word log ∧
    ∀ pick, Admits pick log →
      TypedTracking.Seen e s.count le (replay pick log) (s.initial e) ∧
      TypedStorage.Image (snap e s.count le (replay pick log)) (s.initial e)

theorem originated_iff : Originated s e le log ↔ Origin s e le log := by
  rw [Originated,view_iff,seeded_iff]
  constructor
  · rintro ⟨fit,viewed,written,keys,adm,all⟩
    exact ⟨fit,viewed,written,keys,adm,fun pick h => (all pick h).1⟩
  · intro old
    refine ⟨old.legal,old.object,old.writes,old.assignments,old.admissible,?_⟩
    intro pick h
    have seen := old.cells pick h
    exact ⟨seen,TypedStorage.image_iff.mpr (seen.view (Nat.le_trans old.legal.1 old.legal.2.2))⟩

def Changed (s : TypedTracking.Shape) (e : Element) (le : Bool) (h : Bytes) :=
  TypedStorage.Image (snap e s.count le h) (s.initial e) ∧
  Trace (adjust bufferId (s.next*e.bytes) true) (s.old e h) true (s.post e h) ∧
  TypedStorage.Image (snap e s.next le (s.post e h).data) (s.final e)

theorem changed_iff : Changed s e le mem ↔ Transition s e le mem := by
  rw [Changed,TypedStorage.image_iff,adjust_iff,TypedStorage.image_iff]
  exact ⟨fun ⟨before,resize,after⟩ => ⟨before,resize,after⟩,
    fun old => ⟨old.before,old.resize,old.after⟩⟩

end JsProof.Test262.TypedWithResizeComposition
