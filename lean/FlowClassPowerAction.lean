import FlowClassPowerExpression

/-! Keep the receiver and intermediate heap across Get and Call. A
    strict write evaluates to its RHS, independently of the setter return. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedPower.PowerFlow
open Values (Number Text Datum)
open Objects (Object Descriptor Key)
open Flow (Runs)
open Flow.OrdinaryAccess
open Flow.Effect (Implements)

def resume (base : Nat) : Reply → Code Reply
  | .normal (.object id) => fire id (.object base) []
  | _ => .blocked "not a method"

def target (l : Layout) (base : Nat) : Reply → Flow.Effect.Step Store Reply
  | .normal (.object id) => fun h => some (calls l id (.object base) [] h)
  | _ => fun _ => none

theorem resume_iff (l ops base out) :
    Implements (machine l ops) (resume base out) (target l base out) := by
  cases out with
  | normal v =>
    cases v with
    | object id => exact dispatch l ops id _ _
    | _ => exact Implements.blocked _
  | _ => exact Implements.blocked _

def act (base : Nat) (k : Key) : Operation → Code Reply
  | .read => get fire base k (.object base) 2
  | .call => (get fire base k (.object base) 2).bind (resume base)
  | .write rhs => strict fire base k (number rhs) (.object base) 2

theorem act_iff (l ops base k op) :
    Implements (machine l ops) (act base k op) (fun h => perform (calls l) h base k op) := by
  have ok := dispatch l ops
  have readKey : Implements (machine l ops) (get fire base k (.object base) 2)
      (fun h => Objects.get (calls l) h base k (.object base) 2) := get_iff ok base k (.object base) 2
  intro h out t
  cases op with
  | read => exact readKey
  | write rhs => exact strict_iff ok base k (number rhs) (.object base) 2
  | call =>
    rw [act,readKey.bind (resume_iff l ops base),Flow.Effect.sequence]
    dsimp only [perform]
    cases Objects.get (calls l) h base k (.object base) 2 with
    | none => rfl
    | some pair =>
      rcases pair with ⟨reply,_⟩
      cases reply with
      | normal v => cases v <;> rfl
      | _ => rfl

def probe (e : Expr) (a : Assertion) : Code Unit :=
  (key e a.explicit).bind fun k =>
  (act (receiver a.isStatic) k a.operation).bind fun out =>
    if out = .normal (number a.expected) then .done () else .blocked "unexpected result"

theorem probe_iff {l ops e a h t} :
    Runs (machine l ops) (probe e a) h () t ↔
      perform (calls l) h (receiver a.isStatic)
        (e.reference ops a.explicit) a.operation = some (.normal (number a.expected),t) := by
  rw [probe,known (key_run ..),Runs.bind_iff]
  constructor
  · rintro ⟨out,mid,step,last⟩
    by_cases ok : out = .normal (number a.expected)
    · rw [ite_eq_left ok] at last
      cases last
      rw [ok] at step
      exact (act_iff ..).mp step
    · rw [ite_eq_right ok] at last
      cases last
  · exact fun eq => ⟨_,_,(act_iff ..).mpr eq, by rw [ite_eq_left rfl]; exact .done ..⟩

end JsProof.Test262.ComputedPower.PowerFlow
