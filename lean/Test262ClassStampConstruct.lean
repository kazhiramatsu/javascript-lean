import Test262ClassStampProxy
import Test262ClassStampFields

/-!
ECMA-262 (2025), 10.2.2 and 13.3.7. Base allocation uses the new
target's prototype. The base layer precedes its constructor body. Only
a normal return can initialize a derived layer. The selected object
may differ from the newly allocated receiver.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Stamp
open Values Objects

def readData (h : Store) (receiver : ObjectId) (key : String) : Option Datum := do
  let k ← nameKey key
  let (.normal (.primitive d),_) ←
    Objects.get noCalls h receiver k (.object receiver) h.nodes.length | none
  return d

def runBase (w : World) (fresh : ObjectId) (arg : Option ObjectId) :
    Ctor → Option (Answer ObjectId)
  | .implicit => some (.normal fresh,w)
  | .returnsArgument => some (.normal (arg.getD fresh),w)
  | .beforeReturn method => do
    let (out,after) ← executeMethod w fresh method
    return (out.map (fun _ => fresh),after)
  | .capture key => do
    let value ← readData w.heap fresh key
    let h := {w.heap with extra := {w.heap.extra with cell := value}}
    return (.normal fresh,{w with heap := h})
  | .logProxy =>
    let (proxy,next) := createProxy w fresh true
    some (.normal proxy,next)
  | .forward _ => none

structure Plan where
  prototype : ObjectId
  body : Ctor
  base : Layer
  child : Option Layer
  arg : Option ObjectId
  deriving Repr

def staged (w : World) (defs : List Decl) (q : New) : Option Plan := do
  let cls ← lookup q.target w.heap.extra.classes
  let d ← defs.find? (fun decl => decl.spec.name == q.target)
  let arg ← match q.argument with
    | none => some none
    | some x => (lookup x w.heap.extra.locals).map some
  match cls.layers,d.spec.parent with
  | [base],none => return ⟨cls.proto,d.ctor,base,none,arg⟩
  | [base,child],some parent => do
    let prior ← defs.find? (fun decl => decl.spec.name == parent)
    let forwarded ← match d.ctor with
      | .implicit | .forward true => some arg
      | .forward false => some none
      | _ => none
    return ⟨cls.proto,prior.ctor,base,some child,forwarded⟩
  | _,_ => none

def Plan.baseCall (p : Plan) (w : World) : Option (Answer ObjectId) := do
  let (fresh,h) := w.heap.allocate {prototype := some p.prototype}
  let (status,h) ← installLayer fresh h p.base
  let next := {w with heap := h}
  match status with
  | .normal () => runBase next fresh p.arg p.body
  | .typeError => return (.typeError,next)
  | .throwValue err => return (.throwValue err,next)

def continueOn (receiver : ObjectId) (w : World) (child : Layer) :
    Option (Answer ObjectId) := do
  -- The admitted handler has only a get trap. Defining public fields
  -- through a proxy would require a separate DefineOwnProperty step.
  if (lookup receiver w.routes).isSome && child.fields.any (fun f => !f.hidden) then none
  else
    let (status,h) ← installLayer receiver w.heap child
    return (status.map (fun _ => receiver),{w with heap := h})

def finish (child : Option Layer) (out : Answer ObjectId) : Option (Answer ObjectId) :=
  match child,out with
  | some layer,(.normal receiver,w) => continueOn receiver w layer
  | _,_ => some out

def construct (defs : List Decl) (w : World) (q : New) : Option (Answer ObjectId) := do
  let p ← staged w defs q
  let out ← p.baseCall w
  finish p.child out

theorem selects_override (fresh receiver : ObjectId) (w : World) :
    runBase w fresh (some receiver) .returnsArgument = some (.normal receiver,w) := rfl

theorem selects_fresh (fresh : ObjectId) (w : World) :
    runBase w fresh none .returnsArgument = some (.normal fresh,w) := rfl

theorem abrupt_base {defs w q p after err}
    (plan : staged w defs q = some p)
    (bad : p.baseCall w = some (.throwValue err,after)) :
    construct defs w q = some (.throwValue err,after) := by
  rw [construct,plan]
  change (p.baseCall w >>= finish p.child) = _
  rw [bad]
  cases p.child <;> rfl

theorem type_error_before_child {defs w q p after}
    (plan : staged w defs q = some p)
    (bad : p.baseCall w = some (.typeError,after)) :
    construct defs w q = some (.typeError,after) := by
  rw [construct,plan]
  change (p.baseCall w >>= finish p.child) = _
  rw [bad]
  cases p.child <;> rfl

theorem after_super {defs w q p receiver next child}
    (plan : staged w defs q = some p)
    (base : p.baseCall w = some (.normal receiver,next))
    (derived : p.child = some child) :
    construct defs w q = continueOn receiver next child := by
  rw [construct,plan]
  change (p.baseCall w >>= finish p.child) = _
  rw [base,derived]
  rfl

theorem early_private_access {w : World} {receiver owner name}
    (absent : findSlot w.heap ⟨receiver,owner,name⟩ = none) (v : Datum) :
    let k : Frame := ⟨owner,receiver,.undef⟩
    bodyRun (applyCode 1) w.heap k {effect := some (.read .self name)} =
      some (.typeError,w.heap) ∧
    bodyRun (applyCode 1) w.heap k {effect := some (.write .self name (.literal v))} =
      some (.typeError,w.heap) ∧
    bodyRun (applyCode 1) w.heap k {effect := some (.call .self name (.literal v))} =
      some (.typeError,w.heap) := by
  intro k
  obtain ⟨read,write,call⟩ := wrong_brand (applyCode 1) _ _ v absent
  exact ⟨abrupt_effect _ _ _ k _ _ read,abrupt_effect _ _ _ k _ _ write,
    abrupt_effect _ _ _ k _ _ call⟩

inductive Constructed (defs : List Decl) (w : World) (q : New) : Answer ObjectId → Prop where
  | result : staged w defs q = some p → p.baseCall w = some base →
      finish p.child base = some out → Constructed defs w q out

theorem constructed {defs w q out} (ok : construct defs w q = some out) :
    Constructed defs w q out := by
  rw [construct] at ok
  obtain ⟨p,plan,ok⟩ := splitBind ok
  obtain ⟨base,ran,ok⟩ := splitBind ok
  exact .result plan ran ok

theorem Constructed.derived {defs w q instanceId next p layer}
    (ok : Constructed defs w q (.normal instanceId,next))
    (plan : staged w defs q = some p) (derived : p.child = some layer) :
    ∃ before h, p.baseCall w = some (.normal instanceId,before) ∧
      installLayer instanceId before.heap layer = some (.normal (),h) ∧ next = {before with heap := h} := by
  cases ok with
  | @result saved base _ known ran done =>
    have eq : saved = p := Option.some.inj (known.symm.trans plan)
    subst saved
    rw [derived] at done
    rcases base with ⟨out,before⟩
    cases out with
    | typeError | throwValue _ => cases done
    | normal receiver =>
      change continueOn receiver before layer = _ at done
      rw [continueOn] at done
      split at done
      · cases done
      · obtain ⟨⟨result,h⟩,installed,done⟩ := splitBind done
        cases result with
        | typeError | throwValue _ => cases done
        | normal u =>
          cases u
          cases done
          exact ⟨before,h,ran,installed,rfl⟩
end JsProof.Test262.Classes.Stamp
