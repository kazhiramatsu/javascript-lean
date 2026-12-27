import Test262ClassFactoryRealm

/-!
A missing private slot produces a TypeError in the active public
method's realm. Receiver substitution does not change that realm. The
expected constructor is resolved before the callback, independently of
the method lookup and private-brand check.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

def accessOf (d : Fresh.Dispatch) : Option Fresh.Access :=
  match d.closure.item.body with
  | .access a => some a
  | _ => none

theorem access_of {d a} (ok : accessOf d = some a) : d.closure.item.body = .access a := by
  rw [accessOf] at ok
  cases body : d.closure.item.body <;> rw [body] at ok <;> cases ok
  rfl

def deny (w : World) (e : Expected) (q : Fresh.Call) : Option (Domain × World) := do
  let expected ← e.resolve w
  let d ← q.select w.state
  let a ← accessOf d
  let r ← a.prepare d.closure.ctx d.receiver d.args
  let actual ← lookup d.closure.ctx.owner w.origins
  if r.address.owner = d.closure.ctx.owner ∧
      findSlot d.state.heap r.address = none ∧ actual = expected then
    return (actual,{w with state := d.state})
  else none

def Denied (w : World) (e : Expected) (q : Fresh.Call) (actual : Domain) (after : World) : Prop :=
  e.resolve w = some actual ∧ Fresh.Invoked q w.state (.typeError,after.state) ∧
    ∃ d a r, Fresh.Selected q w.state d ∧ d.closure.item.body = .access a ∧
      Fresh.Prepared a d.closure.ctx d.receiver d.args r ∧
      r.address.owner = d.closure.ctx.owner ∧ findSlot d.state.heap r.address = none ∧
      lookup d.closure.ctx.owner w.origins = some actual ∧ after = {w with state := d.state}

theorem denied {w e q actual after}
    (ok : deny w e q = some (actual,after)) : Denied w e q actual after := by
  rw [deny] at ok
  obtain ⟨expected,res,ok⟩ := splitBind ok
  obtain ⟨d,selected,ok⟩ := splitBind ok
  obtain ⟨a,read,ok⟩ := splitBind ok
  obtain ⟨r,ready,ok⟩ := splitBind ok
  obtain ⟨domain,origin,ok⟩ := splitBind ok
  change (if r.address.owner = d.closure.ctx.owner ∧
      findSlot d.state.heap r.address = none ∧ domain = expected then
    some (domain,{w with state := d.state}) else none) = some (actual,after) at ok
  split at ok
  · rename_i yes
    cases ok
    obtain ⟨owner,absent,eq⟩ := yes
    cases eq
    have body := access_of read
    have ran : d.closure.publicCall d.receiver d.args d.state = some (.typeError,d.state) := by
      rw [Fresh.Closure.publicCall,body]
      exact Fresh.brand_error ready absent
    have called : q.invoke w.state = some (.typeError,d.state) := by
      rw [Fresh.Call.invoke,selected]
      change (d.closure.publicCall d.receiver d.args d.state >>= fun out =>
        q.post.complete out) = _
      rw [ran]
      exact Fresh.failed_first q.post d.state
    exact ⟨res,Fresh.invoked called,d,a,r,Fresh.selected selected,body,Fresh.prepared ready,
      owner,absent,origin,rfl⟩
  · cases ok

theorem Denied.callee {w e q domain after} (ok : Denied w e q domain after) :
    ∃ d, Fresh.Selected q w.state d ∧ lookup d.closure.ctx.owner w.origins = some domain ∧
      d.state = after.state := by
  obtain ⟨_,_,d,_,_,selected,_,_,_,_,origin,rfl⟩ := ok
  exact ⟨d,selected,origin,rfl⟩

theorem Denied.constructor {w expected q domain after}
    (ok : Denied w (.realm expected) q domain after) : expected = domain :=
  Option.some.inj ok.1

theorem Denied.member {w name q domain after}
    (ok : Denied w (.member name) q domain after) :
    ∃ id handle, w.state.object name = some id ∧
      Fresh.getValue w.state id "realm" = some (.object handle) ∧
      lookup handle w.handles = some domain :=
  resolved ok.1

inductive Event where
  | ordinary (v : Fresh.Event)
  | caught (domain : Domain)
  deriving Repr, DecidableEq

def emptyProgram : Fresh.Program := ⟨none,[]⟩

def ordinary (w : World) (c : Fresh.Cmd) : Option (Event × World) := do
  let (evt,next) ← Fresh.step emptyProgram w.state c
  return (.ordinary evt,{w with state := next})

def step (w : World) : Command → Option (Event × World)
  | .action q => ordinary w (.action q)
  | .compare l r => ordinary w (.compare true l r)
  | .throws e q => do
    let (domain,next) ← deny w e q
    return (.caught domain,next)

inductive Passed (w : World) : Command → Event → World → Prop where
  | action : Fresh.Passed emptyProgram w.state (.action q) evt next →
      Passed w (.action q) (.ordinary evt) {w with state := next}
  | compare : Fresh.Passed emptyProgram w.state (.compare true l r) evt next →
      Passed w (.compare l r) (.ordinary evt) {w with state := next}
  | throws : Denied w e q domain after → Passed w (.throws e q) (.caught domain) after

theorem passed {w c evt after} (ok : step w c = some (evt,after)) : Passed w c evt after := by
  cases c with
  | action q =>
    rw [step,ordinary] at ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := splitBind ok
    cases ok
    exact .action (Fresh.passed ran)
  | compare l r =>
    rw [step,ordinary] at ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := splitBind ok
    cases ok
    exact .compare (Fresh.passed ran)
  | throws e q =>
    rw [step] at ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := splitBind ok
    cases ok
    exact .throws (denied ran)
end JsProof.Test262.Classes.Factory
