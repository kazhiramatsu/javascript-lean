import Test262SetterCall

/-! Only registered setter dispatch changes the write rule inside a
getter. Reads keep their original receiver, and subsequent getter
actions observe earlier captures in the same Script heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SetterScripts
open Objects

def action (entries : Registry) (h : Realm) : SearchEffects.Action → Option (Outcome State Unit)
  | .write base property expr => do
    let (.object i,t) ← SearchEffects.evalTerm h base | none
    let key ← property.eval (SearchEffects.project t)
    let (v,u) ← SearchEffects.evalTerm t expr
    return (.normal (),← store entries u i key v)
  | a => a.run h

def actions (entries : Registry) (h : Realm) : List SearchEffects.Action → Option (Outcome State Unit)
  | [] => some (.normal (),h)
  | a :: rest =>
    (action entries h a).bind fun result => Outcome.bind result fun _ t => actions entries t rest

def user (entries : Registry) (h : Realm) (id : ObjectId) (receiver : V) :
    Option (Outcome State V) := do
  let body ← SearchEffects.findBody h id
  let t := SearchEffects.note h id receiver
  match body with
  | .simple p =>
    (actions entries t p.actions).bind fun result => Outcome.bind result fun _ next => p.result.run next receiver
  | other => other.run t receiver

def read (entries : Registry) (h : Realm) (receiver : V) :
    Option Descriptor → Option (Outcome State V)
  | some (.accessor (some id) ..) => user entries h id receiver
  | d => SearchEffects.read h receiver d

def get (entries : Registry) (h : Realm) (base : ObjectId) (key : Key) :
    Option (Outcome State V) :=
  (search h base key h.nodes.length).bind fun hit =>
    read entries h (.object base) (hit.map Found.descriptor)

def total (entries : Registry) : Calls State := fun id receiver _ h =>
  (user entries h id receiver).getD (.typeError,h)

variable {entries : Registry} {h t u : Realm} {name : String} {value : V}
  {base owner setter : ObjectId} {getter : Option ObjectId} {en conf : Bool} {key : Key}

theorem captured_write {object rhs : SearchScripts.Term} {property : SearchScripts.Property}
    (ref : SearchEffects.evalTerm h object = some (.object base,t))
    (index : property.eval (SearchEffects.project t) = some key)
    (evaluated : SearchEffects.evalTerm t rhs = some (value,u))
    (found : search u base key u.nodes.length =
      some (some ⟨owner,.accessor getter (some setter) en conf⟩))
    (entry : resolve setter entries = some name)
    (bound : (SearchEffects.lookup u name).isSome = true) :
    action entries h (.write object property rhs) =
      some (.normal (),commit u setter (.object base) value name) := by
  exact Assign.bind_some_iff.mpr ⟨_,ref,Assign.bind_some_iff.mpr ⟨_,index,
    Assign.bind_some_iff.mpr ⟨_,evaluated,Assign.bind_some_iff.mpr
      ⟨_,(registered found entry bound value).2,rfl⟩⟩⟩⟩

theorem after_update {a : SearchEffects.Action} (step : action entries h a = some (.normal (),t))
    (tail : List SearchEffects.Action) : actions entries h (a :: tail) = actions entries t tail := by
  rw [actions,step]
  rfl

theorem read_result {d : Option Descriptor} {v : V} {out : Outcome State V}
    (ok : read entries h v d = some out) : readDescriptor (total entries) h v d = out := by
  cases d with
  | none => cases ok; rfl
  | some d =>
    cases d with
    | data => cases ok; rfl
    | accessor g =>
      cases g with
      | none => cases ok; rfl
      | some id =>
        change user entries h id v = some out at ok
        change (user entries h id v).getD _ = _
        rw [ok]
        rfl

theorem get_result {out : Outcome State V}
    (ok : get entries h base key = some out) :
    Get (total entries) h base key (.object base) h.nodes.length out := by
  obtain ⟨_,found,readValue⟩ := Assign.bind_some_iff.mp ok
  rw [get_iff,Objects.get,found]
  exact congrArg some (read_result readValue)

theorem inherited {id : ObjectId} {setterId : Option ObjectId} (found : search h base key h.nodes.length =
    some (some ⟨owner,.accessor (some id) setterId en conf⟩)) :
    get entries h base key = user entries h id (.object base) := by
  rw [get,found]
  rfl

def ops (entries : Registry) (functions : CallbackScripts.Table) : ArrayCallback.Ops State :=
  let original := CallbackScripts.ops functions
  {original with base := {original.base with get := get entries}}

end JsProof.Test262.SetterScripts
