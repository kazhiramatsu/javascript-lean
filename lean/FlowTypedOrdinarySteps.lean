import FlowTypedOrdinaryOperation
import FlowSeries
import FlowLinearGuard

/-! Classify the key immediately before each ordinary operation. Verify
the observed completion on the post-operation store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayOrdinaryComposition
open TypedArrayOrdinary
open Flow.Linear (Code machine effect sequence fetch continue_eq lookup_eq)
open Objects (Key ObjectId)
open Values (Text)

def command (arg : Text) : Action → Code Store Unit
  | .detach => .read fun h =>
    if h.extra.detached then .blocked "repeated detach" else .write (detach h) (.done ())
  | .property parent ref op expected =>
    Flow.Linear.insist (allowed (ref.get arg)) <|
      (operation (base parent) (ref.get arg) op).bind fun out =>
        Flow.Linear.require (out = expected) (.done ())

def Trace (arg : Text) (h : Store) (xs : List Action) (t : Store) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (command arg) xs) h) (Flow.VM.start (.done ()) t)

variable {arg : Text} {h t : Store} {a : Action} {xs ys : List Action}

theorem command_iff : Flow.Runs machine (command arg a) h () t ↔
    legal arg a ∧ Step arg h a t := by
  cases a with
  | detach =>
    rw [command,Flow.Runs.read_iff]
    constructor
    · intro ran
      cases off : h.extra.detached with
      | true => rw [off] at ran; cases ran
      | false =>
        rw [off] at ran
        cases Flow.Runs.write_iff.mp ran
        exact ⟨trivial,.detach off⟩
    · rintro ⟨_,ok⟩
      cases ok with
      | detach live => rw [live]; exact .write .done
  | property parent ref op expected =>
    rw [command,Flow.Linear.insist]
    by_cases ok : allowed (ref.get arg) = true
    · rw [ite_eq_left ok,Flow.Runs.bind_iff]
      constructor
      · rintro ⟨v,u,ran,eq⟩
        obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp eq
        cases done
        rw [Flow.Linear.runs_iff,operation_eq] at ran
        exact ⟨allowed_iff.mp ok,.property (effect_iff.mp ran)⟩
      · rintro ⟨_,step⟩
        cases step with
        | property q =>
          exact ⟨_,_,Flow.Linear.runs_iff.mpr ((operation_eq _ _ _ _).trans q.run),
            Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩
    · rw [ite_eq_right ok]
      exact ⟨fun no => (by cases no), fun pair => False.elim (ok (allowed_iff.mpr pair.1))⟩

theorem trace_iff : Trace arg h xs t ↔ (∀ x ∈ xs, legal arg x) ∧ Steps arg h xs t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · intro eq; cases eq; exact ⟨fun _ m => (by cases m),.nil⟩
    · rintro ⟨_,steps⟩; cases steps; rfl
  | cons a xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,head,tail⟩
      obtain ⟨ok,one⟩ := command_iff.mp head
      obtain ⟨all,rest⟩ := ih.mp tail
      refine ⟨fun x mem => ?_,.cons one rest⟩
      rcases List.mem_cons.mp mem with rfl | hit
      · exact ok
      · exact all _ hit
    · rintro ⟨all,steps⟩
      cases steps with
      | cons one rest => exact ⟨_,command_iff.mpr ⟨all _ (.head _),one⟩,
          ih.mpr ⟨fun x hit => all x (.tail _ hit),rest⟩⟩

theorem append_iff : Trace arg h (xs ++ ys) t ↔ ∃ u, Trace arg h xs u ∧ Trace arg u ys t :=
  Flow.Series.trace_append

def Callback (h : Store) (xs : List Action) (off : Bool) (arg : Text) :=
  ∃ t, Trace arg h xs t ∧ t.extra.detached = off ∧ t.node 1 = h.node 1 ∧ t.node 2 = h.node 2

theorem callback_iff {off : Bool} :
    Callback h xs off arg ↔ TypedArrayOrdinary.Callback h xs off arg := by
  constructor
  · rintro ⟨t,ran,post⟩
    obtain ⟨keys,steps⟩ := trace_iff.mp ran
    exact ⟨keys,t,steps,post⟩
  · rintro ⟨keys,t,steps,post⟩
    exact ⟨t,trace_iff.mpr ⟨keys,steps⟩,post⟩

end JsProof.Test262.TypedArrayOrdinaryComposition
