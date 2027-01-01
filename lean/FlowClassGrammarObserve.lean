import FlowClassGrammarRead
import FlowClassGrammarProbe
import FlowClassEvents

/-! Evaluate the left operand before the right, and record the actual
    pair in the event. The expected Boolean is used only for comparison. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.GrammarFlow
open Values Objects ClassFlow Grammar
open Flow (Runs)
open Flow.Effect (Implements)

variable {h t : Store} {a : Grammar.Assertion} {event : Grammar.Observation}
  {xs ys : List Grammar.Assertion} {log : List Grammar.Observation}

theorem same_iff {x y : JSVal} {expected : Bool} :
    Properties.same x y = expected ↔ (x = y ↔ expected = true) := by
  constructor
  · intro eq
    rw [← eq,Properties.same_iff]
  · intro eq
    cases expected with
    | true => exact (Properties.same_iff _ _).mpr (eq.mpr rfl)
    | false =>
      cases hit : Properties.same x y with
      | false => rfl
      | true => cases eq.mp ((Properties.same_iff _ _).mp hit)

def command : Grammar.Assertion → ProgramStep Grammar.Observation
  | .own target key =>
    (destination target).bind fun i =>
    fetch (fun h => h.node i) fun o =>
    choose (o.own (.string key)) fun _ => .done .own
  | .equal same lhs rhs =>
    (reference lhs).bind fun x =>
    (operand rhs).bind fun y =>
    if Properties.same x y = same then .done (.equal same x y)
    else .blocked "class operand mismatch"
  | .verify name key writable =>
    (verify name key writable).bind fun _ => .done (.probe writable)

theorem command_iff :
    Runs machine (command a) h event t ↔ Observed h a event t := by
  constructor
  · intro run
    cases a with
    | own target key =>
      obtain ⟨_,_,resolved,more⟩ := Runs.bind_iff.mp run
      rw [fetch,Runs.read_iff,choose_iff] at more
      obtain ⟨_,node,last⟩ := more
      obtain ⟨_,found,done⟩ := choose_iff.mp last
      cases done
      exact .own ((destination_iff target).mp resolved) node found .assertTrue
    | equal same lhs rhs =>
      obtain ⟨x,_,read,more⟩ := Runs.bind_iff.mp run
      obtain ⟨y,_,got,last⟩ := Runs.bind_iff.mp more
      split at last
      · rename_i equal
        cases last
        exact .equal ((reference_iff _).mp read) ((operand_iff _).mp got) (same_iff.mp equal)
      · cases last
    | verify =>
      obtain ⟨_,_,ran,last⟩ := Runs.bind_iff.mp run
      cases last
      exact .verify (verify_iff.mp ran)
  · intro ok
    cases ok with
    | own resolved node found _ =>
      exact Runs.bind_iff.mpr ⟨_,_,(destination_iff _).mpr resolved,
        .read (choose_iff.mpr ⟨_,node,choose_iff.mpr ⟨_,found,.done⟩⟩)⟩
    | equal first second checked =>
      refine Runs.bind_iff.mpr ⟨_,_,(reference_iff _).mpr first,Runs.bind_iff.mpr
        ⟨_,_,(operand_iff _).mpr second,?_⟩⟩
      rw [ite_eq_left (same_iff.mpr checked)]
      exact .done
    | verify observed => exact Runs.bind_iff.mpr ⟨(),_,verify_iff.mpr observed,.done⟩

def sequence (xs : List Grammar.Assertion) := Flow.Events.compile command xs

theorem sequence_iff : Runs machine (sequence xs) h log t ↔ Checked h xs log t := by
  induction xs generalizing h log with
  | nil =>
    constructor
    · intro run; cases run; exact .done
    · intro ok; cases ok; exact .done
  | cons x xs ih =>
    rw [sequence,Flow.Events.cons]
    constructor
    · rintro ⟨_,_,_,one,more,rfl⟩
      exact .next (command_iff.mp one) (ih.mp more)
    · intro ok
      cases ok with
      | next first tail => exact ⟨_,_,_,command_iff.mpr first,ih.mpr tail,rfl⟩

def Evaluates (h : Store) (xs : List Grammar.Assertion)
    (log : List Grammar.Observation) (t : Store) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (sequence xs) h) (Flow.VM.start (.done log) t)

theorem append_iff : Evaluates h (xs ++ ys) log t ↔
    ∃ left mid right, Evaluates h xs left mid ∧ Evaluates mid ys right t ∧
      log = left ++ right := Flow.Events.trace_append

end JsProof.Test262.Classes.GrammarFlow
