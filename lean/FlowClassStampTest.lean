import FlowClassStampConstruct

/-! Local declarations restore the enclosing class scope, keeping heap
    and cell effects. A deliberately unreachable tail requires an abrupt
    exit before that tail. Only a matching exception resumes execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

abbrev Exit := Objects.Completion Unit

def leave (w : World) (tail : Bool) (out : Exit) : Task Exit :=
  match tail, out with
  | true, .normal () => .blocked "reached assertion after a throwing initializer"
  | _, status => .read fun next => .write (w.leave next.heap) (.done status)

theorem leave_iff {w s t : World} {out status : Exit} {tail : Bool} :
    Runs machine (leave w tail out) s status t ↔
      (out = .normal () → tail = false) ∧ status = out ∧ t = w.leave s.heap := by
  cases tail <;> cases out
  case true.normal => exact ⟨fun bad => (by cases bad),fun ⟨no,_⟩ => by cases no rfl⟩
  all_goals
    constructor
    · intro ran
      have done := Runs.write_iff.mp (Runs.read_iff.mp ran)
      cases done
      exact ⟨fun eq => by cases eq <;> rfl,rfl,rfl⟩
    · rintro ⟨_,rfl,rfl⟩; exact .read (.write .done)

def attempt (defs : List Stamp.Decl) : Stamp.Test → Task Exit
  | .make q => (construct defs q).bind fun out => .done (out.map fun _ => ())
  | .call q => (invoke q).bind fun out => .done (out.map fun _ => ())
  | .declare d tail => .read fun w =>
    (body (declaration d.spec)).bind (leave w tail)

variable {defs : List Stamp.Decl} {w t : World} {status : Exit} {test : Stamp.Test} {kind : ErrorKind}

theorem attempt_iff :
    Runs machine (attempt defs test) w status t ↔ Tried defs w test status t := by
  constructor
  · intro ran
    cases test with
    | make q =>
      obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp ran
      cases done
      exact .make (construct_iff.mp made)
    | call q =>
      obtain ⟨_,_,called,done⟩ := Runs.bind_iff.mp ran
      cases done
      exact .call ((invoke_iff _).mp called)
    | declare d tail =>
      obtain ⟨_,_,declared,last⟩ := body_bind.mp (Runs.read_iff.mp ran)
      obtain ⟨away,rfl,rfl⟩ := leave_iff.mp last
      exact .declare ((declaration_iff _).mp declared) away
  · intro tried
    cases tried with
    | make ok => exact Runs.bind_iff.mpr ⟨_,_,construct_iff.mpr ok,.done⟩
    | call ok => exact Runs.bind_iff.mpr ⟨_,_,(invoke_iff _).mpr ok,.done⟩
    | declare ok away =>
      exact .read (body_bind.mpr ⟨_,_,(declaration_iff _).mpr ok,leave_iff.mpr ⟨away,rfl,rfl⟩⟩)

def catchAs (defs : List Stamp.Decl) (kind : ErrorKind) (test : Stamp.Test) : Task Unit :=
  (attempt defs test).bind fun out =>
  .read fun w =>
  if kind.accepts w out then .done () else .blocked "wrong exception"

theorem catchAs_iff :
    Runs machine (catchAs defs kind test) w () t ↔
      ∃ out, Tried defs w test out t ∧ kind.Caught t out := by
  rw [catchAs,Runs.bind_iff]
  constructor
  · rintro ⟨out,_,ran,last⟩
    rw [Runs.read_iff] at last
    split at last <;> cases last
    exact ⟨out,attempt_iff.mp ran,(ErrorKind.accepts_iff _ _ _).mp (by assumption)⟩
  · rintro ⟨out,ran,caught⟩
    refine ⟨out,t,attempt_iff.mpr ran,.read ?_⟩
    rw [ite_eq_left ((ErrorKind.accepts_iff _ _ _).mpr caught)]
    exact .done

theorem before_tail {d : Stamp.Decl}
    (run : Runs machine (catchAs defs kind (.declare d true)) w () t) :
    ∃ status h, Runs ClassFlow.machine (declaration d.spec) w.heap status h ∧
      status ≠ .normal () ∧ t.heap.extra.cell = h.extra.cell := by
  obtain ⟨status,attempted,caught⟩ := catchAs_iff.mp run
  obtain ⟨h,decl,raised,cell⟩ := attempted.before_unreachable caught
  exact ⟨status,h,(declaration_iff _).mpr decl,raised,cell⟩

end JsProof.Test262.Classes.StampFlow
