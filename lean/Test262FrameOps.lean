import Test262FrameBody
import ObjectCallbackDispatch

/-! Each call pairs its supplied arguments with the frame that actually
executed its body. A consumer of the trace can recover both the raw and
bound this, the argument record and the return for every logged visit. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.FrameScripts
open Objects Values ArrayCallback

structure Closure where
  id : ObjectId
  body : Callback

abbrev Table := List (String × Closure)

def boxed (h : Realm) : V → Option (Outcome State ObjectId)
  | .symbol _ | .primitive (.big _) => none
  | v => box h v

def base : ArraySearch.Ops State where
  box := boxed
  get h i k := (read h i k).map (fun v => (.normal v,h))
  has h i k := (search h i k h.nodes.length).map (fun found => (.normal found.isSome,h))
  convert h v := liftResult h (JoinScripts.numericPrimitive (effects h) v)

def apply (strict : Bool) (body : Callback) (h : Realm) (call : Invocation) :
    Option (Outcome State V) := do
  let (e,t) ← enter strict h call
  let (flow,after) ← body.code.eval ⟨body.params,e⟩ t
  return (.normal (flow.getD .undef),after)

def ops (strict : Bool) (fn : Closure) : Ops State where
  base := base
  callable _ v := decide (v = .object fn.id)
  invoke h call := apply strict fn.body h call
  allocate h i len := liftResult h (CallbackScripts.allocate (effects h) i len)
  create h i n v := liftResult h (CallbackScripts.create (effects h) i n v)

inductive Applied (strict : Bool) (body : Callback) (h : Realm) (call : Invocation) :
    Outcome State V → Prop
  | normal : Enters strict h call e t → Runs ⟨body.params,e⟩ t body.code flow after →
      Applied strict body h call (.normal (flow.getD .undef),after)

variable {strict : Bool} {body : Callback} {h t : Realm} {call : Invocation}
  {result : Outcome State V}

theorem apply_iff : apply strict body h call = some result ↔ Applied strict body h call result := by
  constructor
  · intro ok
    obtain ⟨⟨e,mid⟩,began,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨flow,after⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq; exact .normal (enter_iff.mp began) (eval_iff.mp ran)
  · rintro ⟨began,ran⟩
    rw [apply,enter_iff.mpr began]
    simp only [Bind.bind,Option.bind,ran.result]
    rfl

theorem Applied.deterministic {other : Outcome State V}
    (a : Applied strict body h call result) (b : Applied strict body h call other) :
    result = other := Option.some.inj ((apply_iff.mpr a).symm.trans (apply_iff.mpr b))

def history (h : Realm) := (h.extra.entered,h.extra.arguments)

theorem Allocation.preserved {kind : Allocation} {v : V} (ok : kind.eval h = some (v,t)) :
    history t = history h := by
  cases kind with
  | branded | routine => cases ok; rfl
  | plain =>
    obtain ⟨_,_,eq⟩ := Assign.map_some ok
    cases eq; rfl
  | child =>
    obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq; rfl

theorem update_history {f : Frame} {id : String} {v : V} (ok : update f h id v = some t) :
    history t = history h := by
  obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq; rfl

theorem ResultExpr.preserved {f : Frame} {v : V} {result : ResultExpr}
    (evaluated : result.eval f h = some (v,t)) : history t = history h := by
  cases result with
  | empty => cases evaluated; rfl
  | value =>
    obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp evaluated
    cases eq; rfl
  | fresh => exact Allocation.preserved evaluated

theorem Runs.preserved {f : Frame} {flow : Flow} {code : Body} (ran : Runs f h code flow t) :
    history t = history h := by
  induction ran with
  | skip => rfl
  | assign _ stored => exact update_history stored
  | increment stored =>
    obtain ⟨v,_,rest⟩ := Assign.bind_some_iff.mp stored
    cases v with
    | primitive d =>
      cases d with
      | number n =>
        obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp rest
        exact update_history ok
      | _ => cases rest
    | _ => cases rest
  | finish evaluated => exact ResultExpr.preserved evaluated
  | yes _ _ _ ih | no _ _ _ ih | exit _ ih => exact ih
  | next _ _ first second => exact second.trans first

theorem this_history {x y : V} (ok : BindsThis box global h strict x y t) :
    history t = history h := by
  cases ok with
  | exactValue | null | undef | reference => rfl
  | wrapper _ hit =>
    obtain ⟨_,_,_,_,_,_,stored,_⟩ := Assign.freshBox_effect hit
    unfold history
    rw [stored]; rfl

theorem Enters.logged {e : Entry} (entered : Enters strict h call e t) :
    history t = (e :: h.extra.entered,e.arguments :: h.extra.arguments) := by
  cases entered with
  | @mk receiver mid i next bound eq =>
    have first := this_history bound
    have second : history (arguments mid call.args).2 =
        (mid.extra.entered,(arguments mid call.args).1 :: mid.extra.arguments) := rfl
    rw [eq] at second
    have left : next.extra.entered = h.extra.entered :=
      (congrArg Prod.fst second).trans (congrArg Prod.fst first)
    have right : next.extra.arguments = i :: h.extra.arguments :=
      (congrArg Prod.snd second).trans (congrArg (i :: ·) (congrArg Prod.snd first))
    exact Prod.ext (congrArg (_ :: ·) left) right

theorem Applied.logged (ok : Applied strict body h call result) :
    ∃ e t, Enters strict h call e t ∧
      history result.2 = (e :: h.extra.entered,e.arguments :: h.extra.arguments) := by
  cases ok with
  | normal began ran => exact ⟨_,_,began,ran.preserved.trans began.logged⟩

theorem visited {fn : Closure} {r : Request} {tr : Trail State} {event : Event}
    (ok : Executes (ops strict fn) h r tr) (logged : event ∈ tr.events)
    (called : event.call = some call) :
    ∃ q : Loop State, q.request = r ∧
      (∃ boxed, ArraySearch.toObject base h r.receiver = some (.normal q.receiver,boxed)) ∧
      ∃ s x prior result, Arguments q s event.index x call ∧
        Applied strict fn.body prior call result := by
  obtain ⟨q,_,origin,receiver,prior,s,x,result,args,invoked⟩ := ok.callback logged called
  exact ⟨q,origin,receiver,s,x,prior,result,args,apply_iff.mp invoked⟩

end JsProof.Test262.FrameScripts
