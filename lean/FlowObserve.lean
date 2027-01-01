import FlowRules
import ObjectArrayCallback

/-!
Compare a Flow computation with a Test262 operation on the same heap.
Abstract over the representation of normal results. Thrown values,
TypeErrors, lexical frames and the complete resulting heap are fixed.
A missing reference outcome supplies no execution evidence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Observation
open Objects (Outcome)

def exit (f : B → A) : Objects.Completion B → Exit A
  | .normal b => .ok (f b)
  | .typeError => .error .typeError
  | .throwValue x => .error (.throwValue x)

def Match (sys : Machine) (s : World) (h : Heap) (p : Action A)
    (ref : Option (Outcome Slots B)) (f : B → A) : Prop :=
  ∀ r t, ref = some (r,t) → Runs sys p {s with heap := h} (exit f r) {s with heap := t}

variable {A B C D : Type} {sys : Machine} {s : World} {h : Heap} {a : A} {b : B}
  {p : Action A} {obs : Option (Outcome Slots B)} {f : B → A} {g : D → C}

theorem Match.pure (same : a = f b) :
    Match sys s h (Act.pure a) (some (.normal b,h)) f := by
  intro r t got
  cases got
  cases same
  exact .done

theorem Match.typeError :
    Match sys s h (Act.stop .typeError) (some (.typeError,h)) f := by
  intro r t got
  cases got
  exact .done

theorem Match.bind {k : A → Action C} {ref : B → Heap → Option (Outcome Slots D)}
    (first : Match sys s h p obs f)
    (later : ∀ x t, Match sys s t (k (f x)) (ref x t) g) :
    Match sys s h (Act.bind p k) (obs.bind fun u => u.bind ref) g := by
  intro r t got
  obtain ⟨⟨result,u⟩,seen,next⟩ := Objects.Assign.bind_some_iff.mp got
  have ran := first result u seen
  cases result with
  | normal x => exact ran.thenDo (later x u _ _ next)
  | typeError => cases next; exact ran.bind .done
  | throwValue e => cases next; exact ran.bind .done

theorem Match.map {k : A → C} {ref : B → D}
    (first : Match sys s h p obs f) (same : ∀ x, k (f x) = g (ref x)) :
    Match sys s h (Act.bind p fun x => Act.pure (k x)) (obs.map (Outcome.map ref)) g := by
  intro r t got
  obtain ⟨⟨result,u⟩,seen,eq⟩ := Objects.Assign.map_some got
  have ran := first result u seen
  cases result with
  | normal x =>
    cases eq
    exact ran.thenDo (by rw [same]; exact .done)
  | typeError => cases eq; exact ran.bind .done
  | throwValue e => cases eq; exact ran.bind .done

def record : Exit A → Option (Objects.Completion A)
  | .ok a => some (.normal a)
  | .error .typeError => some .typeError
  | .error (.throwValue v) => some (.throwValue v)
  | _ => none

theorem record_sound {out : Exit A} {answer : Objects.Completion A}
    (seen : record out = some answer) : out = exit id answer := by
  cases out with
  | ok => cases seen; rfl
  | error e => cases e <;> cases seen <;> rfl

/-- The fuel applies to one operation. A native error without a matching
profile completion, a timeout or an unsupported feature gives no answer. -/
def observe (m : Module) (s : World) (fuel : Nat) (h : Heap) (p : Action A) :
    Option (Outcome Slots A) :=
  match run (expand m) fuel p {s with heap := h} with
  | .done r t =>
    if t.frames = s.frames ∧ t.receiver = s.receiver then
      (record r).map fun c => (c,t.heap)
    else none
  | _ => none

theorem observe_sound (m : Module) (s : World) (fuel : Nat) (h : Heap) (p : Action A) :
    Match (system m) s h p (observe m s fuel h p) id := by
  intro c t e
  unfold observe at e
  cases seen : run (expand m) fuel p {s with heap := h} with
  | done r u =>
    rw [seen] at e
    simp only at e
    split at e
    · next same =>
      obtain ⟨x,recorded,eq⟩ := Objects.Assign.map_some e
      cases eq
      have ran := run_sound (m := system m) seen
      rw [record_sound recorded, show u = {s with heap := u.heap} by
        cases u; cases s; obtain ⟨rfl,rfl⟩ := same; rfl] at ran
      exact ran
    · cases e
  | _ => rw [seen] at e; cases e

end JsProof.Flow.Observation
