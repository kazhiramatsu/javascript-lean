import FlowClassCopyChange

/-! Getter effects run while the copy is still traversing its original
    key list. They can change a later descriptor. The profile rolls back
    an unsupported callback to its entry state and reports TypeError. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CopyScripts.CopyFlow
open Values (Text Number)
open Objects (Key ObjectId Descriptor Object)
open Flow.Linear (effect machine expansion sequence runs_iff effect_of_implements)

variable {h t : Realm} {i : ObjectId}

def getter : Getter → Command V
  | .read lit => .done lit.eval
  | .count =>
    .read fun h =>
      Flow.Linear.fetch h.extra.count fun n =>
        if n < 9007199254740991 then
          .write (modify h fun l => {l with count := some (n+1)}) (.done (num (n+1)))
        else .blocked "counter outside the exact range"
  | .mark =>
    .read fun h =>
      Flow.Linear.insist h.extra.flag.isSome
        (.write (modify h fun l => {l with flag := some true}) (.done .undef))
  | .push lit =>
    .read fun h =>
      Flow.Linear.fetch h.extra.log fun log =>
        .write (modify h fun l => {l with log := some (log ++ [lit.eval])}) (.done .undef)
  | .change name erase xs => change name erase xs

theorem getter_effect (body : Getter) (s : Realm) :
    effect (getter body) s = body.run s := by
  cases body with
  | read => rfl
  | change => exact change_effect ..
  | count =>
    rw [getter,effect,Flow.Linear.lookup,Getter.run]
    cases s.extra.count with
    | none => rfl
    | some n =>
      simp only [Option.bind_eq_bind,Option.bind_some,guard]
      by_cases valid : n < 9007199254740991
      · rw [ite_eq_left valid,ite_eq_left valid]; rfl
      · rw [ite_eq_right valid,ite_eq_right valid]; rfl
  | mark =>
    rw [getter,effect,Flow.Linear.test,Getter.run]
    cases s.extra.flag <;> rfl
  | push =>
    rw [getter,effect,Flow.Linear.lookup,Getter.run]
    cases s.extra.log <;> rfl

def readBody (id : ObjectId) : Command (Objects.Completion V) :=
  .read fun s =>
    Flow.Linear.fetch (Realm.functionAt s id) fun body =>
      (getter body).bind fun v => .done (.normal v)

theorem produced (id : ObjectId) (s : Realm) :
    effect (readBody id) s =
      ((Realm.functionAt s id).bind (Getter.run s)).map (fun r => (.normal r.1,r.2)) := by
  rw [readBody,effect,Flow.Linear.lookup]
  cases Realm.functionAt s id with
  | none => rfl
  | some body =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,getter_effect]
    cases body.run s <;> rfl

def fire : Flow.OrdinaryAccess.Dispatcher Locals Empty Empty := fun id _ args =>
  match args with
  | [] => Flow.Linear.onBlocked (readBody id) (.done .typeError)
  | _ => .done .typeError

theorem calls_iff : Flow.OrdinaryAccess.Dispatches machine fire callbacks := by
  intro id self args s out u
  rw [runs_iff]
  dsimp only [fire,callbacks]
  cases args with
  | cons =>
    cases (Realm.functionAt s id).bind (Getter.run s) <;> rfl
  | nil =>
    dsimp only [Flow.Linear.onBlocked]
    rw [effect,Flow.Linear.resume_effect,produced]
    cases (Realm.functionAt s id).bind (Getter.run s) <;> rfl

end JsProof.Test262.CopyScripts.CopyFlow
