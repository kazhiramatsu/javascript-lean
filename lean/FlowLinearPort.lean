import FlowLinearComponent
import FlowVisitSequence

/-! Include local instructions in a requesting machine without adding
hidden calls. Only the projected part of the outer store may change.
A driver built from such instructions exposes its entire call boundary. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Port

variable {S W Q R A : Type}

def port (l : Projection S W) : Component S Empty Empty W Q R where
  view := l.view
  put := l.put
  read_put := l.read_put
  put_read := l.put_read
  last := l.last
  send := Empty.elim
  pack := Empty.elim
  unpack _ := none
  roundtrip r := nomatch r

def includeCode (l : Projection S W) (x : Code S A) : Plan W Q R A := (port l).lift id x

theorem fits (l : Projection S W) (m : System W Q R) : (port l).Fits machine m :=
  ⟨(fun q => nomatch q),fun q => nomatch q⟩

variable {l : Projection S W} {m : System W Q R} {x : Code S A}
  {a : A} {w z : W} {q : Q} {e : Expansion W Q R}

theorem runs :
    Runs m (includeCode l x) w a z ↔ ∃ t, effect x (l.view w) = some (a,t) ∧ z = l.put w t := by
  rw [includeCode,(fits l m).iff]
  constructor
  · rintro ⟨v,t,h,rfl,rfl⟩; exact ⟨t,Linear.runs_iff.mp h,rfl⟩
  · rintro ⟨t,h,rfl⟩; exact ⟨a,t,Linear.runs_iff.mpr h,rfl,rfl⟩

theorem visits (bad : Visits e (includeCode l x) w q z) : False := by
  unfold includeCode at bad
  induction x generalizing w with
  | done | blocked => cases bad
  | read k ih =>
    rw [Component.lift] at bad
    cases bad with
    | read h => exact ih _ h
  | write t y ih =>
    rw [Component.lift] at bad
    cases bad with
    | read h => cases h with
      | write h => exact ih h
  | request i _ => exact nomatch i

def expand (l : Projection S W) (interpreter : Q → Code S R) : Expansion W Q R :=
  fun op => includeCode l (interpreter op)

theorem send {interpreter : Q → Code S R} {r : R} :
    Runs (plain (expand l interpreter)) (.send q) w r z ↔
      ∃ t, effect (interpreter q) (l.view w) = some (r,t) ∧ z = l.put w t := by
  rw [Plan.send,Runs.request_iff]
  constructor
  · rintro ⟨_,v,u,h,k⟩; cases k; exact runs.mp h
  · intro h; exact ⟨trivial,r,z,runs.mpr h,.done⟩

end JsProof.Flow.Linear.Port
