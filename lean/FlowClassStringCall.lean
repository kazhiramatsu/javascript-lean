import FlowClassStringOperand
import FlowClassStringConvert
import FlowClassOrdinarySet
import Test262StringCoercion

/-! Counter effects happen before the method exit. A throwing getter or
    method allocates the exception in the caller's current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringScripts.StringFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open Flow.Linear.Gate (changed)
open Flow.Linear (effect_of_implements)

def raise : OutcomeCode V :=
  (object (proto 6)).bind fun v => .done (.throwValue v)

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun _ _ _ => raise

theorem fires : Flow.OrdinaryAccess.Dispatches machine fire getter := by
  intro i recv args h out t
  rw [Flow.Linear.runs_iff]
  rfl

def get (i : ObjectId) (k : Key) : OutcomeCode V :=
  Flow.OrdinaryAccess.get fire i k (.object i) 3

theorem get_effect (i k h) : effect (get i k) h = lookup h i k :=
  effect_of_implements (Flow.OrdinaryAccess.get_iff fires i k _ 3) h

def tick : Option String → Code Unit
  | none => .done ()
  | some name => .read fun h => fetch (h.extra.binding name) fun b =>
      insist (decide (b.counter ∧ h.extra.count name < 9007199254740991)) <|
        .write {h with extra.ticks := name :: h.extra.ticks} (.done ())

theorem tick_effect (x h) : effect (tick x) h = (bump x h).map receipt := by
  cases x with
  | none => rfl
  | some name =>
    rw [tick,effect,bump]
    apply found
    intro b
    apply given
    intro _
    rfl

def body (b : Body) : OutcomeCode V :=
  (tick b.tick).bind fun _ =>
    match b.exit with
    | .give x => (basic x).bind fun v => .done (.normal v)
    | .raise => raise

theorem body_effect (b h) : effect (body b) h = invoke b h := by
  rw [body,invoke]
  apply changed (tick_effect b.tick h)
  intro t
  cases b.exit with
  | raise => rfl
  | give x =>
    apply receiving (basic_effect x t)
    intros
    rfl

theorem interrupted {name h out t} (hit : Runs machine (body ⟨some name,.raise⟩) h out t) :
    t.extra.ticks = name :: h.extra.ticks ∧ out = .throwValue (.object h.nodes.length) := by
  rw [Flow.Linear.runs_iff,body_effect] at hit
  exact abrupt_keeps_ticks hit

def ordinary (j i : ObjectId) : OutcomeCode V := .read fun h =>
  match j with
  | 2 => .done (.normal (.object i))
  | 3 => .done (.normal (.primitive (.text (Assignments.ascii "[object Object]"))))
  | 4 => fetch (h.extra.arrays.find? (fun p => p.1 == i)) fun (_,entry) =>
      fetch (BigIntWidth.joined entry) fun units => .done (.normal (.primitive (.text units)))
  | _ => fetch (unbox h j i) fun v => .done (.normal v)

def dispatch (fn recv : V) : OutcomeCode V :=
  match fn,recv with
  | .object j,.object i => .read fun h =>
    match user h j with
    | some b => body b
    | none => ordinary j i
  | _,_ => .blocked "invalid method receiver"

theorem dispatch_effect (fn recv args h) : effect (dispatch fn recv) h = call h fn recv args := by
  rcases fn with _|j|_ <;> rcases recv with _|i|_ <;> try rfl
  dsimp only [dispatch,effect,call]
  cases user h j with
  | some b =>
    rw [body_effect]
  | none =>
    rw [ordinary,effect]
    rcases j with _|(_|(_|(_|(_|j)))) <;> try rfl
    all_goals
      apply Reads.visit
      rintro x
      first
      | rfl
      | apply Reads.visit
        intros
        rfl

def methods : Flow.Coercion.Methods State Empty Empty :=
  ⟨get,callable,fun fn recv _ => dispatch fn recv⟩

theorem models : Flow.Coercion.Models machine methods conversion := by
  refine ⟨fun i k => Flow.OrdinaryAccess.get_iff fires i k _ 3,fun _ _ => rfl,?_⟩
  intro fn recv args h out t
  rw [Flow.Linear.runs_iff,methods]
  exact (dispatch_effect fn recv args h) ▸ Iff.rfl

end JsProof.Test262.StringScripts.StringFlow
