import FlowTemporalDensePlan

/-!
Read, branch, run an effect, and check a supplied local invariant.
The captured world used by a continuation must be its actual input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDense
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalMerge (Calendars)
open TemporalBoundary (Host)
open TemporalBoundary.Dense
open Flow (Runs)
variable {S α β : Type} {w t u m : World S} {a b l h : Calendars}
  {i j : ObjectId} {n : Nat} {v : V} {vs : List V} {r : Host}

def check (f : World S → Calendars → Prop) : Program S :=
  ⟨Unit, fun _ => .read fun s => .done (f s.1 s.2)⟩

theorem check_iff {f : World S → Calendars → Prop} :
    Pass (check f) w a t b ↔ f w a ∧ t = w ∧ b = a := by
  constructor
  · intro h
    obtain ⟨_,q,run,valid⟩ := pass_iff.mp h
    have step := Runs.read_iff.mp run
    obtain ⟨rfl,same⟩ := Runs.done_iff.mp step
    cases same
    exact ⟨valid,rfl,rfl⟩
  · rintro ⟨yes,rfl,rfl⟩
    exact pass_iff.mpr ⟨(),_,.read .done,yes⟩

def before (cond : World S → Calendars → Prop) (x : Program S) : Program S :=
  seq (check cond) x

theorem before_iff {cond : World S → Calendars → Prop} {x : Program S} :
    Pass (before cond x) w a t b ↔ cond w a ∧ Pass x w a t b := by
  rw [before,seq_iff]
  constructor
  · rintro ⟨u,l,claim,ran⟩
    obtain ⟨valid,rfl,rfl⟩ := check_iff.mp claim
    exact ⟨valid,ran⟩
  · rintro ⟨valid,ran⟩
    exact ⟨w,a,check_iff.mpr ⟨valid,rfl,rfl⟩,ran⟩

def after (x : Program S) (cond : World S → Calendars → Prop) : Program S :=
  seq x (check cond)

theorem after_iff {cond : World S → Calendars → Prop} {x : Program S} :
    Pass (after x cond) w a t b ↔ Pass x w a t b ∧ cond t b := by
  rw [after,seq_iff]
  constructor
  · rintro ⟨u,l,ran,claim⟩
    obtain ⟨valid,rfl,rfl⟩ := check_iff.mp claim
    exact ⟨ran,valid⟩
  · rintro ⟨ran,valid⟩
    exact ⟨t,b,ran,check_iff.mpr ⟨valid,rfl,rfl⟩⟩

def capture (body : World S → Calendars → Program S) : Program S :=
  choose fun s : State S => before (fun w a => s = (w,a)) (body s.1 s.2)

theorem capture_iff {body : World S → Calendars → Program S} :
    Pass (capture body) w a t b ↔ Pass (body w a) w a t b := by
  rw [capture,choose_iff]
  constructor
  · rintro ⟨s,run⟩
    obtain ⟨rfl,ran⟩ := before_iff.mp run
    exact ran
  · exact fun ran => ⟨(w,a),before_iff.mpr ⟨rfl,ran⟩⟩

def update (f : World S → Calendars → State S) : Program S :=
  ⟨Unit,fun _ => .read fun s => .write (f s.1 s.2) (.done True)⟩

theorem update_iff {f : World S → Calendars → State S} :
    Pass (update f) w a t b ↔ f w a = (t,b) := by
  constructor
  · intro ok
    obtain ⟨_,p,ran,_⟩ := pass_iff.mp ok
    exact (Runs.done_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp ran))).2
  · intro eq
    exact pass_iff.mpr ⟨(),True,.read (.write (Runs.done_iff.mpr ⟨rfl,eq⟩)),trivial⟩

def abort : Program S := ⟨Unit,fun _ => .blocked "unsupported Temporal iteration"⟩

theorem abort_iff : Pass abort w a t b ↔ False := by
  constructor
  · intro ok
    obtain ⟨_,_,run,_⟩ := pass_iff.mp ok
    cases run
  · exact False.elim

end JsProof.Test262.TemporalDense
