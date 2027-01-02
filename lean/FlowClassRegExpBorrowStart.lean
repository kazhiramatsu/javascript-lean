import FlowClassRegExpBorrowBox

/-! Installation precedes acquisition. The Get's lookup base can differ
    from the original receiver passed to a getter and the method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBorrow.BorrowFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine expectTrue Confirms)
open Values (Datum Text)
open StringScripts (World proto getter)
open StringScripts.StringFlow (Code V basic basic_effect object allocate fire fires)
open RegExpMatch.AccessFlow (path path_effect resolves assign assign_effect assigned)
open RegExpCursor (Method)

def acquire (m : Method) (v : V) : Option ObjectId → Code Unit
  | none => .done ()
  | some _ => (baseId v).bind fun i =>
    (Flow.OrdinaryAccess.get fire i m.target.1 v 3).bind fun got =>
      expectTrue (decide (got = .normal (.object m.target.2)))

theorem acquire_iff {m v holder h u} :
    Runs machine (acquire m v holder) h () u ↔ Accessed m h v holder u := by
  cases holder with
  | none => exact ⟨fun seen => by cases seen; rfl,fun eq => by cases eq; exact .done⟩
  | some i =>
    rw [acquire,Flow.Linear.joined,baseId_effect,Accessed]
    constructor
    · rintro ⟨j,t,box,more⟩
      obtain ⟨x,w,ran,done⟩ := Runs.bind_iff.mp more
      obtain ⟨eq,rfl⟩ := (Confirms.test _ _).run.mp done
      cases of_decide_eq_true eq
      exact ⟨j,t,box,Objects.get_iff.mpr ((Flow.OrdinaryAccess.get_iff fires _ _ _ _).mp ran)⟩
    rintro ⟨j,t,box,read⟩
    exact ⟨j,t,box,.bind ((Flow.OrdinaryAccess.get_iff fires _ _ _ _).mpr
      (Objects.get_iff.mp read)) ((Confirms.test _ _).run.mpr ⟨decide_eq_true rfl,rfl⟩)⟩

def bindMethod (m : Method) (x : Subject) : Code V :=
  (receiver x).bind fun v =>
  (path (x.refs ++ source m)).bind fun _ =>
  (publish m (x.place v)).bind fun _ =>
  (acquire m v (x.place v)).bind fun _ => .done v

theorem bind_iff {m x v u} :
    Runs machine (bindMethod m x) initial v u ↔ Bound m x v u := by
  rw [bindMethod,Flow.Linear.joined,receiver_effect]
  constructor
  · rintro ⟨_,h,made,next⟩
    obtain ⟨_,_,lookup,thenSet⟩ := Runs.bind_iff.mp next
    obtain ⟨resolved,rfl⟩ := (path_effect _ _).run.mp lookup
    obtain ⟨_,t,written,thenRead⟩ := Runs.bind_iff.mp thenSet
    obtain ⟨_,_,access,last⟩ := Runs.bind_iff.mp thenRead
    cases last
    exact ⟨_,t,made,resolves.mp resolved,publish_iff.mp written,acquire_iff.mp access⟩
  rintro ⟨h,t,made,ok,written,access⟩
  exact ⟨v,h,made,.bind ((path_effect _ _).run.mpr ⟨resolves.mpr ok,rfl⟩)
    (.bind (publish_iff.mpr written) (.bind (acquire_iff.mpr access) .done))⟩

end JsProof.Test262.RegExpBorrow.BorrowFlow
