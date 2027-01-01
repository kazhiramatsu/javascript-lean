import FlowAsyncDelegateAcquire

/-! Deferred then is a host call. Resumption inspects the done field
    before value. An abrupt read or non-object result prevents the
    value lookup. Each read retains the store returned by the getter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System}

def deferred (q : Setup) (fn : Nat) : Code Ready :=
  (load (fun h => some (call q fn (.object 2) [.object 7,.object 8] h))).bind fun r =>
    pureStep (Ready.rejected <$> fault r)

theorem deferred_exact (q : Setup) (fn : Nat) :
    Models sys (deferred q fn) (fun h => thenJob q h fn) := by
  let action : Effect Reply := fun h => some (call q fn (.object 2) [.object 7,.object 8] h)
  let convert := fun r => pureStep (Ready.rejected <$> fault r)
  apply Models.agrees (f:=chain action (fun r h => (Ready.rejected <$> fault r).map fun x => (x,h)))
  · exact Models.bind (next:=convert) (loaded action) fun _ => pure_model _
  intro h
  unfold thenJob chain action
  cases call q fn (.object 2) [.object 7,.object 8] h with
  | mk r t =>
    dsimp only [Bind.bind,Option.bind]
    cases fault r <;> rfl

def afterDone (q : Setup) (r : Reply) : Code Answer :=
  match r with
  | .normal (.primitive (.flag done)) => load (fun h => inspectValue q h done)
  | .normal _ => .blocked "expected a Boolean done field"
  | e => pureStep (Answer.failed <$> fault e)

def continueAt (q : Setup) : Ready → Code Answer
  | .rejected e => .done (.failed e)
  | .primitive _ => .done (.failed .typeError)
  | .result => (field q .done).bind (afterDone q)

def fromDone (q : Setup) (r : Reply) : Effect Answer := fun h => do
  match r with
  | .normal (.primitive (.flag done)) => inspectValue q h done
  | .normal _ => none
  | e => return (.failed (← fault e),h)

theorem done_exact (q : Setup) (r : Reply) :
    Models sys (afterDone q r) (fromDone q r) := by
  cases r with
  | normal v =>
    cases v
    case primitive d =>
      cases d
      case flag value => exact loaded (fun h => inspectValue q h value)
      all_goals
        intro h s xs a w
        constructor
        · intro bad; cases bad
        · rintro ⟨_,bad,_⟩; cases bad
    all_goals
      intro h s xs a w
      constructor
      · intro bad; cases bad
      · rintro ⟨_,bad,_⟩; cases bad
  | typeError => exact pure_model (some (Answer.failed .typeError))
  | throwValue v =>
    apply Models.agrees (pure_model _)
    intro h
    change _ = (do return (Answer.failed (← fault (.throwValue v)), h))
    cases fault (.throwValue v) <;> rfl

theorem resume_exact (q : Setup) (r : Ready) :
    Models sys (continueAt q r) (fun h => resume q h r) := by
  cases r with
  | rejected e => exact pure_model (some (Answer.failed e))
  | primitive => exact pure_model (some (Answer.failed .typeError))
  | result =>
    exact Models.bind (g:=fromDone q) (loaded (fun h => read q h .done)) (done_exact q)

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.deferred_exact
#print axioms JsProof.Test262.AsyncDelegateComposition.done_exact
#print axioms JsProof.Test262.AsyncDelegateComposition.resume_exact
