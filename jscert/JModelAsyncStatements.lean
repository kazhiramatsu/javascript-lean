import JModelAsyncReactions

/-!
Keep the effectful script prefix separate from the host verdict.
The caller reaches the first await before installing the chain. An
abrupt statement suppresses all later statements in the same prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncScript
open Test262 Flow.Linear

def invoke : Async.Head → Op Nat
  | .start input => start Async.undef input
  | .asyncCall body => .read fun s =>
    let id := s.promises.fresh
    .write (s.alloc.push (.start id))
      ((enter id Async.undef body).bind fun _ => .done id)

theorem invoke_eq (head : Async.Head) (s : Store) :
    effect (invoke head) s = Async.invoke s head := by
  cases head with
  | start input => exact start_eq _ input s
  | asyncCall body =>
    rw [invoke,effect,effect,sequence,enter,execute_eq,Async.invoke]
    dsimp only [Async.enter]
    cases Async.execute ⟨s.promises.fresh,Async.undef,Async.unitResult,body.cleanup⟩
      (s.alloc.push (.start s.promises.fresh)) body.code <;> rfl

def attach (id : Nat) : List Async.Pair → Op Nat
  | [] => .done id
  | pair::more => .read fun s =>
      let dest := s.promises.fresh
      .write s.alloc ((update fun u => u.subscribe id (.link dest pair)).bind fun _ =>
        attach dest more)

theorem attach_eq (id : Nat) (links : List Async.Pair) (s : Store) :
    effect (attach id links) s = Async.chain s id links := by
  induction links generalizing s id with
  | nil => rfl
  | cons pair more ih =>
    rw [attach,effect,effect,sequence,update_eq,Async.chain]
    dsimp only
    rcases s.alloc.subscribe id (.link s.promises.fresh pair) with _ | u
    · rfl
    exact ih _ u

def save (name : Option String) (id : Nat) (s : Store) : Store :=
  match name with
  | none => s
  | some x => s.bindVar x (.promise id)

def statements : List Async.Statement → Op Async.Main
  | [] => .done .normal
  | .init name x :: more =>
    (evaluate Async.undef x).bind fun v =>
      (changeStore fun s => s.bindVar name v).bind fun _ => statements more
  | .effect op :: more =>
    (perform Async.undef op).bind fun result =>
      match result with
      | none => statements more
      | some e => .done (.abrupt e)
  | .raise x :: _ => (evaluate Async.undef x).bind fun e => .done (.abrupt e)
  | .chain head links name :: more =>
    (invoke head).bind fun first =>
      (attach first links).bind fun id =>
        (changeStore (save name id)).bind fun _ => statements more

theorem statements_eq (code : List Async.Statement) (s : Store) :
    effect (statements code) s = Async.scriptRun s code := by
  induction code generalizing s with
  | nil => rfl
  | cons stmt rest ih =>
    cases stmt with
    | init name x =>
      rw [statements,sequence,eval_eq,Async.scriptRun]
      rcases s.eval Async.undef x with _ | ⟨v,t⟩
      · rfl
      exact ih (t.bindVar name v)
    | effect op =>
      rw [statements,sequence,perform_eq,Async.scriptRun]
      rcases s.effect Async.undef op with _ | ⟨result,t⟩
      · rfl
      cases result with
      | none => exact ih t
      | some => rfl
    | raise x =>
      rw [statements,sequence,eval_eq,Async.scriptRun]
      rcases s.eval Async.undef x with _ | ⟨_,_⟩ <;> rfl
    | chain head links name =>
      rw [statements,sequence,invoke_eq,Async.scriptRun]
      rcases Async.invoke s head with _ | ⟨first,t⟩
      · rfl
      dsimp only [Bind.bind,Option.bind]
      rw [sequence,attach_eq]
      rcases Async.chain t first links with _ | ⟨id,u⟩
      · rfl
      exact ih (save name id u)

end JsProof.JSCert.Registered.AsyncScript
