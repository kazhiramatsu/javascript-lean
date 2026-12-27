import Test262SpeciesInit

/-! The proof observes a Test262 assertion only after the method has
completed. Catching an exception carries its final heap to subsequent
assertions. Method lookup is limited to unmodified Array methods. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesScripts
open Objects

def Call.input (h : Realm) (c : Call) : Option (ObjectId × Option V × Realm) := do
  let i ← c.receiver.resolve h
  if !c.borrowed then
    let (.normal true,_) ← isArray h i | none
  match c.mapper with
  | none => return (i,none,h)
  | some expr =>
    let (v,t) ← expr.eval h
    return (i,some v,t)

def apply (h : Realm) (id : ObjectId) (fn : Option V) : Method → Option (Outcome State V)
  | .map => do
    let some cb := fn | none
    ArrayCallback.invoke ops h ⟨.map,.object id,cb,none⟩ budget
  | .filter => do
    let some cb := fn | none
    ArrayCallback.invoke ops h ⟨.filter,.object id,cb,none⟩ budget
  | .flat => do
    guard fn.isNone
    flatten h id none
  | .flatMap => do
    guard fn.isSome
    flatten h id fn

def Call.run (h : Realm) (c : Call) : Option (Outcome State V) := do
  let (i,f,t) ← c.input h
  apply t i f c.method

def compare (x : V) (s : Scalar) : Bool :=
  s.eval.any (fun value => ArrayScripts.same false x (.primitive value))

def Observation.check (h : Realm) : Observation → Option Bool
  | .same id expected => do return compare (← lookup h id) expected
  | .length id expected => do
    let i ← objectNamed h id
    let some base ← resolve h i | none
    let o ← h.node base
    let some (.data v ..) := o.own Assign.lengthKey | none
    return compare v expected
  | .proto target r => do
    let id ← objectNamed h target
    let some base ← resolve h id | none
    let o ← h.node base
    let fn ← r.resolve h
    let some ctor ← resolve h fn | none
    let ref ← h.node ctor
    let some (.data (.object expectedId) ..) := ref.own prototypeKey | none
    return o.prototype == some expectedId
  | .array id => do
    let (.normal result,_) ← isArray h (← objectNamed h id) | none
    return result
  | .builtin _ => some true

def step (h : Realm) : Statement → Option Realm
  | .assign fresh id init => do
    let (v,t) ← init.eval h
    bind fresh t id v
  | .write r k init => write h r k init
  | .define r k desc => accessor h r k desc
  | .revoke name => do revoke h (← objectNamed h name)
  | .invoke fresh id call => do
    let (.normal v,t) ← call.run h | none
    bind fresh t id v
  | .throws kind call => do
    let (out,t) ← call.run h
    guard (matchesError t kind out)
    return t
  | .assertValue obs => do
    guard (← obs.check h)
    return h

def execute (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: ss => (step h s).bind fun t => execute t ss

def check (cross : Bool) (ss : List Statement) : Bool :=
  admitted cross ss && (execute initial ss).isSome

theorem caught {h t : Realm} {call : Call} {kind : Fault} {out : Objects.Completion V}
    (invoked : call.run h = some (out,t)) (caught : matchesError t kind out = true)
    (ss : List Statement) : execute h (.throws kind call :: ss) = execute t ss := by
  rw [execute,step,invoked]
  dsimp only [Bind.bind,Option.bind]
  rw [caught]
  rfl

end JsProof.Test262.SpeciesScripts
