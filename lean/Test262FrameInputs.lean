import Test262FrameOps
import Test262FrameRead

/-! Declaration instantiation, array method lookup, explicit .call
receivers and callback arguments. Method installation and closure names
are protected from source-level assignments. A plain function value or
eval cannot be used as a callback through an unknown reference. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.FrameScripts
open Objects Values ArrayCallback

def emptyConstructor (h : Realm) : Realm :=
  let (proto,t) := h.allocate SearchScripts.plain
  let ctor := (CallbackScripts.routine 0).put prototypeKey (.data (.object proto) true false false)
  let (i,next) := t.allocate ctor
  bindName next "foo" (.object i)

def register (h : Realm) (body : Callback) : Closure × Realm :=
  let (i,t) := h.allocate (CallbackScripts.routine body.params.length)
  (⟨i,body⟩,t)

def instantiate (fns : Table) (h : Realm) : List Statement → Option (Table × Realm)
  | [] => some (fns,h)
  | .declaration name code :: ss => do
    guard ((lookup h name).isNone)
    let (fn,next) := register h code
    instantiate ((name,fn) :: fns) (bindName next name (.object fn.id)) ss
  | .constructor :: ss => do
    guard ((lookup h "foo").isNone)
    instantiate fns (emptyConstructor h) ss
  | _ :: ss => instantiate fns h ss

def hoist (ss : List Statement) := instantiate [] initial ss

def Target.eval (fns : Table) (h : Realm) : Target → Option (Closure × Realm)
  | .named id => do
    let (_,fn) ← fns.find? (fun item => item.1 == id)
    let .object i ← lookup h id | none
    guard (i == fn.id)
    return (fn,h)
  | .literal body => some (register h body)

def Input.eval (h : Realm) : Input → Option (V × Realm)
  | .plain value => lifted h (value.eval (project h))
  | .fresh a => a.eval h
  | .capture items => do
    let (vs,t) ← lifted h (SearchScripts.evalList SearchScripts.Term.eval (project h) items)
    let (i,next) := arguments t vs
    return (.object i,next)
  | .prototype => do return (.object (← constructorPrototype h),h)
  | .evaluator => some (.object evalId,h)
  | .global => some (.object FrameScripts.global,h)
  | .read name prop => do
    let .object i ← lookup h name | none
    return (← FrameScripts.read h i (← prop.eval (project h)),h)
  | .field k value => do
    let (v,t) ← lifted h (value.eval (project h))
    return allocate t (SearchScripts.plain.put k (.fresh v))

def inputs (h : Realm) : List Input → Option (List V × Realm)
  | [] => some ([],h)
  | value :: rest => do
    let (v,t) ← value.eval h
    let (vs,u) ← inputs t rest
    return (v :: vs,u)

def Call.receiver (c : Call) (i : ObjectId) (h : Realm) : Option (V × Realm) :=
  match c.explicit with
  | none => some (.object i,h)
  | some item => item.eval h

def supportedThis : V → Bool
  | .symbol _ | .primitive (.big _) => false
  | _ => true

def Call.request (fns : Table) (h : Realm) (c : Call) : Option (Request × Closure × Realm) := do
  let (.object i,owner) ← c.holder.eval h | none
  let .object method ← read owner i (key c.method) | none
  guard (method = slot c.method)
  let (receiver,t) ← c.receiver i owner
  let (fn,u) ← c.callback.eval fns t
  let (args,after) ← inputs u c.extra
  let r : Request := ⟨c.method,receiver,.object fn.id,args.head?⟩
  guard (r.method.folds || supportedThis (r.extra.getD .undef))
  return (r,fn,after)

def Call.eval (strict : Bool) (fns : Table) (h : Realm) (c : Call) : Option (Outcome State V) :=
  (c.request fns h).bind fun (r,fn,t) => invoke (ops strict fn) t r SearchScripts.budget

def Invoked (strict : Bool) (fns : Table) (h : Realm) (c : Call) (result : Outcome State V) : Prop :=
  ∃ r fn t tr, c.request fns h = some (r,fn,t) ∧ Executes (ops strict fn) t r tr ∧
    tr.events.length ≤ SearchScripts.budget ∧ (tr.result,tr.heap) = result

variable {fns : Table} {h t : Realm} {c : Call} {strict : Bool}
  {fn : Closure} {r : Request} {result : Outcome State V}

theorem call_iff : c.eval strict fns h = some result ↔ Invoked strict fns h c result := by
  rw [Call.eval,Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨r,fn,t⟩,hit,done⟩
    obtain ⟨tr,ran,room,eq⟩ := invoke_iff.mp done
    exact ⟨r,fn,t,tr,hit,ran,room,eq⟩
  · rintro ⟨r,fn,t,tr,hit,ran,room,eq⟩
    exact ⟨(r,fn,t),hit,invoke_iff.mpr ⟨tr,ran,room,eq⟩⟩

private theorem guarded {P : Prop} [Decidable P] {x : Unit}
    (ok : (guard P : Option Unit) = some x) : P := by
  by_cases yes : P
  · exact yes
  · unfold guard at ok
    rw [ite_eq_right yes] at ok
    cases ok

theorem ordered (ok : c.request fns h = some (r,fn,t)) :
    ∃ i owner receiver before after args,
      c.holder.eval h = some (.object i,owner) ∧
      (∀ call, get call owner i (key c.method) (.object i) owner.nodes.length =
        some (.normal (.object (slot c.method)),owner)) ∧
      c.receiver i owner = some (receiver,before) ∧ c.callback.eval fns before = some (fn,after) ∧
      inputs after c.extra = some (args,t) ∧
      r = ⟨c.method,receiver,.object fn.id,args.head?⟩ := by
  obtain ⟨⟨obj,owner⟩,held,found⟩ := Assign.bind_some_iff.mp ok
  cases obj with
  | object i =>
    obtain ⟨v,seen,after⟩ := Assign.bind_some_iff.mp found
    cases v with
    | object method =>
      obtain ⟨_,accepted,middle⟩ := Assign.bind_some_iff.mp after
      have eq : method = slot c.method := guarded accepted
      subst method
      obtain ⟨⟨receiver,before⟩,received,next⟩ := Assign.bind_some_iff.mp middle
      obtain ⟨⟨fn,u⟩,created,rest⟩ := Assign.bind_some_iff.mp next
      obtain ⟨⟨args,final⟩,evaluated,guarded⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp guarded
      cases done
      exact ⟨i,owner,receiver,before,u,args,held,read_get seen,received,created,evaluated,rfl⟩
    | _ => cases after
  | _ => cases found

end JsProof.Test262.FrameScripts
