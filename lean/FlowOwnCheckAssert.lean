import FlowOwnCheckQuery

/-!
An assertion emits an event only after the actual result is compared.
The two admitted error assertions consume disjoint completion kinds.
Both preserve effects from key conversion, including allocation of a
fresh thrown object in the explicit harness-error case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OwnCheckComposition
open Objects OwnCheck
open IntrinsicPlans (Code Machine system Trace seq seq_iff trace_iff ensure ensure_iff)
open GeneratorMeta (V flag unpack)
open Flow (Runs)
variable {A B : Type} {sys : Machine OwnCheck.Context} {s t u : State}
  {i : ObjectId} {k : Key} {v x : V} {name : String} {a : A} {b : B}
  {q : Query} {c : Command} {p : OwnCheck.Program} {cs ds : List Command}

variable {term : OwnCheck.Term} {e : OwnCheck.Event} {harness : Bool}

def boolean (n : Nat) : Objects.Completion V → Op V
  | .normal (.primitive (.flag b)) => .done (negated b n)
  | _ => .blocked "expected a normal Boolean answer"

theorem boolean_iff {n : Nat} {result : Objects.Completion V} :
    Runs sys (boolean n result) s v t ↔
      ∃ b, result = .normal (flag b) ∧ v = negated b n ∧ s = t := by
  constructor
  · intro run
    cases result with
    | normal x =>
      cases x with
      | primitive datum =>
        cases datum <;> cases run
        exact ⟨_,rfl,rfl,rfl⟩
      | _ => cases run
    | _ => cases run
  · rintro ⟨b,rfl,rfl,rfl⟩
    exact .done

def eval : OwnCheck.Term → Op V
  | .question q n => (query q).bind (boolean n)
  | a => fetch fun s => plain s a

theorem eval_iff : Runs sys (eval term) s v t ↔ term.Evaluates s v t := by
  cases term with
  | question queryArg n =>
    rw [eval,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,last⟩
      obtain ⟨_,rfl,eq,rfl⟩ := boolean_iff.mp last
      exact ⟨_,query_iff.mp first,eq⟩
    · rintro ⟨b,seen,rfl⟩
      exact ⟨_,_,query_iff.mpr seen,.done⟩
  | _ => exact fetch_iff.trans (and_congr_right' eq_comm)

def assertion (term : OwnCheck.Term) (expect : V) (e : OwnCheck.Event) : Op Unit :=
  (eval term).bind fun value => seq (ensure (decide (value = expect))) (event e)

theorem assertion_iff : Runs sys (assertion term v e) s () t ↔ Asserts s term v e t := by
  rw [assertion,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    obtain ⟨_,test,last⟩ := seq_iff.mp tail
    obtain ⟨yes,rfl⟩ := ensure_iff.mp test
    cases of_decide_eq_true yes
    exact ⟨_,eval_iff.mp first,event_iff.mp last⟩
  · rintro ⟨_,seen,eq⟩
    exact ⟨_,_,eval_iff.mpr seen,seq_iff.mpr
      ⟨_,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩,event_iff.mpr eq⟩⟩

def handle (harness : Bool) (result : Objects.Completion V) : Op Unit :=
  match result,harness with
  | .typeError,false | .throwValue _,true => event (.caught harness)
  | _,_ => .blocked "assert.throws received a different completion"

def throws (harness : Bool) (q : Query) : Op Unit := (query q).bind (handle harness)

theorem throws_iff : Runs sys (throws harness q) s () t ↔ Caught s q harness t := by
  rw [throws,Runs.bind_iff]
  constructor
  · rintro ⟨result,_,run,last⟩
    cases result with
    | normal => cases harness <;> cases last
    | typeError =>
      cases harness with
      | true => cases last
      | false => rw [event_iff.mp last]; exact .typeError (query_iff.mp run)
    | throwValue =>
      cases harness with
      | false => cases last
      | true => rw [event_iff.mp last]; exact .harness (query_iff.mp run)
  · intro caught
    cases caught with
    | typeError seen | harness seen =>
      exact ⟨_,_,query_iff.mpr seen,event_iff.mpr rfl⟩

theorem no_false_catch (normal : Trace (query q) s (.normal v) t) :
    ¬ Trace (throws harness q) s () u := by
  intro ran
  obtain ⟨_,_,first,last⟩ := IntrinsicPlans.bind_iff.mp ran
  cases (query_exclusive normal first).1
  cases harness <;> cases trace_iff.mp last

end JsProof.Test262.OwnCheckComposition
