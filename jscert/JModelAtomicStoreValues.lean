import Test262AtomicStoreViews
import JModelAsyncWaitInput

/-!
Read the literal list in order. At each lowering step evaluate the
target conversion, its independent reference value and the scalar used
for the control write before constructing the three instructions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicStoreValues
open Test262 Test262.AtomicStoreViews
open AtomicCell (Scalar)
open AtomicViews (Instruction)
open Flow.Linear (Code machine fetch insist)
open AsyncWaitInput (fetch_iff guard_iff)
variable {xs : List AtomicStoreViews.Expr} {q : List Item} {x : Item} {big : Bool}
    {body : Body} {ops : List Instruction} {a b : Scalar}

def prepare : List AtomicStoreViews.Expr → Code Unit (List Item)
  | [] => .done []
  | e::es => fetch e.eval fun v => (prepare es).bind fun tail => .done (v::tail)

theorem prepare_iff : Flow.Runs machine (prepare xs) () q () ↔ Prepared xs q := by
  induction xs generalizing q with
  | nil =>
    rw [prepare,Flow.Runs.done_iff]
    exact ⟨fun ⟨e,_⟩ => by cases e; exact .nil,fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | cons e es ih =>
    rw [prepare,fetch_iff]
    constructor
    · rintro ⟨v,first,tail⟩
      obtain ⟨rest,_,next,last⟩ := Flow.Runs.bind_iff.mp tail
      obtain ⟨rfl,_⟩ := Flow.Runs.done_iff.mp last
      exact .cons first (ih.mp next)
    · intro h
      cases h with
      | cons first next =>
        exact ⟨_,first,Flow.Runs.bind_iff.mpr ⟨_,(),ih.mpr next,.done⟩⟩

def convert (big : Bool) (x : Item) : Code Unit (Scalar × Scalar) :=
  fetch (store big x.output) fun target =>
    fetch (reference big x.output) fun expected =>
      insist (decide (target.value = expected)) <|
        fetch (control big x.output) fun sample => .done (target,sample)

theorem convert_iff : Flow.Runs machine (convert big x) () (a,b) () ↔ Worked big x a b := by
  rw [convert,fetch_iff]
  constructor
  · rintro ⟨target,actual,rest⟩
    obtain ⟨value,expected,tail⟩ := fetch_iff.mp rest
    obtain ⟨valid,last⟩ := guard_iff.mp tail
    obtain ⟨sample,checked,done⟩ := fetch_iff.mp last
    obtain ⟨eq,_⟩ := Flow.Runs.done_iff.mp done
    cases eq
    cases of_decide_eq_true valid
    exact ⟨actual,expected,checked⟩
  · intro h
    exact ⟨_,h.target,fetch_iff.mpr ⟨_,h.expected,guard_iff.mpr
      ⟨decide_eq_true rfl,fetch_iff.mpr ⟨_,h.assign,.done⟩⟩⟩⟩

def lower (body : Body) : List Item → Code Unit (List Instruction)
  | [] => .done []
  | x::xs => (convert body.big x).bind fun (t,s) =>
      (lower body xs).bind fun rest => .done (body.one t s rest)

theorem lower_iff : Flow.Runs machine (lower body q) () ops () ↔ Assigned body q ops := by
  induction q generalizing ops with
  | nil =>
    rw [lower,Flow.Runs.done_iff]
    exact ⟨fun ⟨e,_⟩ => by cases e; exact .nil,fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    rw [lower,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨t,s⟩,_,one,tail⟩
      obtain ⟨rest,_,next,last⟩ := Flow.Runs.bind_iff.mp tail
      obtain ⟨rfl,_⟩ := Flow.Runs.done_iff.mp last
      exact .cons (convert_iff.mp one) (ih.mp next)
    · intro h
      cases h with
      | cons first next =>
        exact ⟨_,(),convert_iff.mpr first,Flow.Runs.bind_iff.mpr
          ⟨_,(),ih.mpr next,.done⟩⟩

end JsProof.JSCert.Registered.AtomicStoreValues
