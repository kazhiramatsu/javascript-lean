import FlowLinearQuery

/-! Run a closed query in a stateful continuation. All heap effects
belong to the continuation. Failure stops before its first operation. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear

variable {S A B : Type}

def ask (q : Query.Op A) (k : A → Code S B) : Code S B :=
  (isolate () q).bind fun pair => k pair.1

theorem ask_eq (q : Query.Op A) (k : A → Code S B) (s : S) :
    effect (ask q k) s = (Query.eval q >>= fun a => effect (k a) s) := by
  rw [ask,sequence,isolate_eq,Query.result]
  cases Query.eval q <;> rfl

theorem ask_iff {q : Query.Op A} {k : A → Code S B} {s t : S} {b : B} :
    Runs machine (ask q k) s b t ↔
      ∃ a, VM.Trace expansion (VM.start q ()) (VM.start (.done a) ()) ∧
        Runs machine (k a) s b t := by
  rw [runs_iff,ask_eq]
  constructor
  · cases hit : Query.eval q with
    | none => intro no; cases no
    | some a => intro ok; exact ⟨a,Query.trace.mpr hit,runs_iff.mpr ok⟩
  · rintro ⟨a,ok,ran⟩
    rw [Query.trace.mp ok]
    exact runs_iff.mp ran

end JsProof.Flow.Linear
