import Test262AccessorEffects

/-! A setter with one formal writes its supplied value to a captured
Script binding. Only an actual call to a registered setter may change it.
OrdinarySet keeps the original receiver even for an inherited setter.
Array data writes and length changes continue to use the array model. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SetterScripts
open Objects
abbrev V := Objects.Value
abbrev State := SearchEffects.State
abbrev Realm := SearchEffects.Realm
abbrev Registry := List (ObjectId × String)

def resolve (setter : ObjectId) : Registry → Option String
  | [] => none
  | (id,target) :: rest => if id = setter then some target else resolve setter rest

def commit (h : Realm) (id : ObjectId) (receiver value : V) (target : String) : Realm :=
  SearchEffects.bindName (SearchEffects.note h id receiver) target value

def external (entries : Registry) : Calls State := fun id receiver args h =>
  match resolve id entries, args with
  | some name, [value] =>
    if (SearchEffects.lookup h name).isSome then (.normal .undef,commit h id receiver value name)
    else (.typeError,h)
  | _, _ => (.typeError,h)

def store (entries : Registry) (h : Realm) (base : ObjectId) (key : Key) (value : V) :
    Option Realm := do
  match ← search h base key h.nodes.length with
  | some ⟨_,.accessor _ (some _) ..⟩ =>
    let (.normal true,t) ← Objects.set (external entries) h base key value (.object base) h.nodes.length | none
    return t
  | _ => SearchEffects.write h base key value

variable {entries : Registry} {h t : Realm} {name : String} {value receiver : V}
  {base owner setter : ObjectId} {getter : Option ObjectId} {en conf : Bool} {key : Key}

theorem resolves_head (id : ObjectId) (name : String) (rest : Registry) :
    resolve id ((id,name) :: rest) = some name := by rw [resolve,ite_eq_left rfl]

theorem committed (h : Realm) (id : ObjectId) (receiver value : V) (name : String) :
    SearchEffects.lookup (commit h id receiver value name) name = some value ∧
      (commit h id receiver value name).extra.calls = (id,receiver) :: h.extra.calls ∧
      (commit h id receiver value name).nodes = h.nodes := by
  refine ⟨?_,rfl,rfl⟩
  exact CallbackScripts.binding_hit rfl (by change decide (name = name) = true; exact decide_eq_true rfl)

theorem registered
    (found : search h base key h.nodes.length =
      some (some ⟨owner,.accessor getter (some setter) en conf⟩))
    (entry : resolve setter entries = some name)
    (bound : (SearchEffects.lookup h name).isSome = true)
    (value : V) :
    Objects.Set (external entries) h base key value (.object base) h.nodes.length
      (.normal true,commit h setter (.object base) value name) ∧
    store entries h base key value = some (commit h setter (.object base) value name) := by
  have actual : Objects.set (external entries) h base key value (.object base) h.nodes.length =
      some (.normal true,commit h setter (.object base) value name) := by
    rw [Objects.set,found]
    change some (Outcome.map (fun _ => true)
      (external entries setter (.object base) [value] h)) = _
    unfold external; rw [entry]
    dsimp only
    rw [ite_eq_left bound]
    rfl
  refine ⟨Objects.set_iff.mpr actual,?_⟩
  rw [store,found]
  dsimp only [Bind.bind,Option.bind]
  rw [actual]
  rfl

theorem stored
    (found : search h base key h.nodes.length =
      some (some ⟨owner,.accessor getter (some setter) en conf⟩))
    (ok : store entries h base key value = some t) :
    ∃ name, resolve setter entries = some name ∧ (SearchEffects.lookup h name).isSome = true ∧
      Objects.Set (external entries) h base key value (.object base) h.nodes.length (.normal true,t) ∧
      t = commit h setter (.object base) value name := by
  have reject (failed : external entries setter (.object base) [value] h = (.typeError,h)) : False := by
    have denied : Objects.set (external entries) h base key value (.object base) h.nodes.length =
        some (.typeError,h) := by
      rw [Objects.set,found]
      change some (Outcome.map (fun _ => true)
        (external entries setter (.object base) [value] h)) = _
      rw [failed]
      rfl
    rw [store,found] at ok
    dsimp only [Bind.bind,Option.bind] at ok
    rw [denied] at ok
    cases ok
  cases known : resolve setter entries with
  | none => exact False.elim (reject (by unfold external; rw [known]))
  | some dest =>
    cases existsName : (SearchEffects.lookup h dest).isSome with
    | false =>
      apply False.elim
      apply reject
      unfold external; rw [known]
      dsimp only
      rw [existsName]
      rfl
    | true =>
      obtain ⟨actual,result⟩ := registered found known existsName value
      have eq := Option.some.inj (ok.symm.trans result)
      subst t
      exact ⟨dest,rfl,existsName,actual,rfl⟩

end JsProof.Test262.SetterScripts
