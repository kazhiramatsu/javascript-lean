import ObjectRegExpLegacySnapshotRealm
import ObjectForInExact

/-! Snapshot all six fields and enumerate the resulting ordinary record
in key order. Each loop iteration reads the constructor using the key
from enumeration, then the saved value. Success requires identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Objects.RegExpLegacySnapshot
open Values (Text)
open RegExpLegacyAccess (Slot Name World Convert constructor call ordinary_get read)
open JsProof.Objects.ForIn (Body Walk still start)

def keys := columns.map (fun c => c.label true)

theorem literal (cast : Convert Unit) (r : Result) (c : Column) :
    access cast (globals r) owner (c.label false) (r.value c) :=
  getter _ _ _ _ _ rfl rfl rfl (fun _ => rfl)

theorem alias (cast : Convert Unit) (r : Result) (c : Column) :
    access cast (saved r) owner (c.label true) (r.value c) :=
  getter _ _ _ _ _ rfl rfl rfl (fun _ => rfl)

theorem recorded (cast : Convert Unit) (r : Result) (c : Column) :
    access cast (saved r) recordId (c.label true) (r.value c) := by
  apply get_iff.mpr
  cases c <;> rfl

def compare (cast : Convert Unit) : Body (RegExpLegacyAccess.State Unit) := fun k h => do
  let (.normal x,t) ← get (call owner cast) h owner (.string k) (.object owner) 3 | none
  let (.normal y,u) ← get (call owner cast) t recordId (.string k) (.object recordId) 3 | none
  if x = y then some u else none

theorem compared (cast : Convert Unit) (r : Result) (c : Column) :
    compare cast (c.label true) (saved r) = some (saved r) := by
  unfold compare
  rw [get_iff.mp (alias cast r c)]
  dsimp only [Option.bind_eq_bind,Option.bind,pure]
  rw [get_iff.mp (recorded cast r c)]
  exact ite_eq_left rfl

theorem walked {S : Type} {h t : Heap S} {cursor : ForIn.Cursor} {ks : List Text}
    (visit : Walk still h cursor ks t) (body : Body S)
    (ok : ∀ k ∈ ks, body k h = some h) : Walk body h cursor ks t := by
  induction visit with
  | done closed => exact .done closed
  | skip step _ ih => exact .skip step (ih ok)
  | emit step update _ ih =>
    cases update
    exact .emit step (ok _ (.head _)) (ih fun _ member => ok _ (.tail _ member))

theorem listed (r : Result) :
    Walk still (saved r) (start recordId) keys (saved r) :=
  ForIn.sound (fuel:=14) rfl

theorem all (cast : Convert Unit) (r : Result) :
    Walk (compare cast) (saved r) (start recordId) keys (saved r) := by
  apply walked (listed r)
  have accepts (cs : List Column) : ∀ k ∈ cs.map (fun c => c.label true),
      compare cast k (saved r) = some (saved r) := by
    induction cs with
    | nil => intro k member; cases member
    | cons c cs ih =>
      intro k member
      cases member with
      | head => exact compared cast r c
      | tail _ rest => exact ih k rest
  exact accepts columns

def Preserved (cast : Convert Unit) (r : Result) : Prop :=
  ((globals r).allocate (bag r) = (recordId,saved r)) ∧
  (∀ c, access cast (globals r) owner (c.label false) (r.value c)) ∧
  Walk (compare cast) (saved r) (start recordId) keys (saved r)

theorem preserved (cast : Convert Unit) (r : Result) : Preserved cast r :=
  ⟨rfl,literal cast r,all cast r⟩

/-- A second RegExp operation that changed an observed slot cannot
be hidden by the fact that both names still share one getter slot. -/
def updated (r s : Result) : World Unit :=
  {saved r with extra := (globals s).extra}

theorem sensitive (cast : Convert Unit) (r s : Result) (eq : r.extension = s.extension)
    (c : Column) :
    compare cast (c.label true) (updated r s) = some (updated r s) ↔
      s.value c = r.value c := by
  have left : access cast (updated r s) owner (c.label true) (s.value c) :=
    getter _ _ _ _ _ (congrArg (fun en => some (legacy en)) eq) rfl rfl (fun _ => rfl)
  have right : access cast (updated r s) recordId (c.label true) (r.value c) := by
    apply get_iff.mpr
    cases c <;> rfl
  unfold compare
  rw [get_iff.mp left]
  dsimp only [Option.bind_eq_bind,Option.bind,pure]
  rw [get_iff.mp right]
  change (if s.value c = r.value c then some (updated r s) else none) = some _ ↔ _
  split
  next yes => exact ⟨fun _ => yes,fun _ => rfl⟩
  next no => exact ⟨fun h => (by cases h),fun h => False.elim (no h)⟩

end JsProof.Objects.RegExpLegacySnapshot
