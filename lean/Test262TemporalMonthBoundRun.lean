import Test262TemporalMonthBoundWorld

/-!
The same impossibility proof is required for the default call,
explicit constrain, and explicit reject. The new error and the
argument objects of each call persist into the next assertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthBound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric allRead)
open Objects.Intl
open GeneratorMeta (ascii key)

variable {S : Type} {r : Realm} {w t : World S} {s : Civil.System}
  {c : Code} {mode : Mode} {fs : Enumerate.Fields}
variable {q : Program}

def Rejected (strict : Bool) (r : Realm) (s : Civil.System) (w : World S)
    (mode : Mode) (c : Code) (t : World S) :=
  wellFormed c ∧ MonthBound.Absent s c ∧ CaughtTrace strict r w (fields s c) mode t

theorem refuse (strict : Bool) (live : Live r site w) (mode : Mode) (bad : excluded s c) :
    ∃ t, Rejected strict r s w mode c t ∧ w.extendsHeap t := by
  rw [excluded,Bool.and_eq_true,Bool.not_eq_true'] at bad
  have ok : TagOrder.ordinary (fields s c) :=
    show TagOrder.ordinary (fields .hebrew ⟨1,false⟩) from by decide
  obtain ⟨t,trace,kept⟩ := allocateError strict live mode ok
  exact ⟨t,⟨bad.1,absent bad.2,trace⟩,kept⟩

inductive Series (strict : Bool) (r : Realm) (s : Civil.System) :
    World S → List (Mode × Code) → World S → Prop where
  | done {w : World S} : Series strict r s w [] w
  | next {w u t : World S} {mode : Mode} {c : Code} {xs : List (Mode × Code)} :
    Rejected strict r s w mode c u → Series strict r s u xs t →
    Series strict r s w ((mode,c)::xs) t

theorem series {xs : List (Mode × Code)} (strict : Bool) (live : Live r site w)
    (ok : xs.all fun request => excluded s request.2) :
    ∃ t, Series strict r s w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons x xs ih =>
    obtain ⟨mode,c⟩ := x
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,call,kept⟩ := refuse strict live mode ok.1
    obtain ⟨t,later,ex⟩ := ih (live.preserved kept) ok.2
    exact ⟨t,.next call later,World.append kept ex⟩

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (w : World S), Live r site w →
    ∃ t, Series strict r p.system w p.requests t ∧ w.extendsHeap t

theorem verified (ok : check q) (strict : Bool) : Verified strict q :=
  fun _ _ _ live => series strict live ok

theorem realized {strict : Bool} (ok : Verified strict q) :
    ∃ r, ∃ w t : World Unit, Live r site w ∧ Series strict r q.system w q.requests t := by
  have init := TemporalInvalid.Example.live site
  obtain ⟨t,result,_⟩ := ok _ _ _ init
  exact ⟨_,_,t,init,result⟩

end JsProof.Test262.TemporalMonthBound
