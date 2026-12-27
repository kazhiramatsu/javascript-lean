import Test262DeleteConstruct

/-!
Resolve ordinary and super member expressions independently from
their expected diagnostics. Class bodies are strict. Only the ordinary
object method inherits the surrounding Script mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Delete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (constant require_eq)
open CompoundEnv (referenceError referenceMatch)
open AssignmentProperty (Layout declare)

def hooks (ops : Hooks State) : Deletion.Hooks State Unit :=
  ⟨ops,referenceError,fun _ _ _ => none⟩

structure Plan where
  strict : Bool
  start : World
  property : Hooks State
  operand : Deletion.Evaluation State Unit

def Plan.run (p : Plan) :=
  Deletion.run (hooks p.property) p.strict p.operand p.start

def Plan.Deletes (p : Plan) :=
  Deletion.Deletes (hooks p.property) p.strict p.operand p.start

def memberPlan (strict : Bool) (v index : V) : Plan :=
  ⟨strict,initial,CompoundAccess.plain,Deletion.computed (constant v) (constant index)⟩

def readObject (i : Nat) : Expression State := fun h => do
  let (.normal k,t) ← Objects.Compound.Property.key CompoundAccess.plain h (num i) | none
  let value ← ObjectBox.read t ObjectBox.Brand.ordinary.ctor k
  return (.normal value,t)

def parentPlan (strict : Bool) (h : World) (home : ObjectId) (self index : Expression State)
    (props : Hooks State := CompoundAccess.plain) : Plan :=
  ⟨strict,h,props,Deletion.superRef home self index⟩

def poison (strict : Bool) : Option Plan := do
  let (raw,ops,t) := CompoundAccess.makeProperty initial (.failed .harness)
  let (obj,u) := t.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  let (method,w) ← AssignmentProperty.install u obj
  let (.method home receiver,z) ← AssignmentProperty.enter w obj obj method | none
  return parentPlan strict z home (constant (.object receiver)) (constant raw) ops

def beforeSuper : Option Plan := do
  let (base,h) := declare initial none
  let (derived,h) := declare h (some base)
  guard (decide (ObjectBox.lookup h thisName = none))
  -- The body invoked by super() would throw before the final comma operand.
  return parentPlan true h derived.prototype current (CompoundAccess.raiseError .harness)

def Case.plan (strict : Bool) : Case → Option Plan
  | .member v k => some (memberPlan strict v k)
  | .missing i j => some ⟨strict,initial,CompoundAccess.plain,
      Deletion.computed (readObject i) (constant (num j))⟩
  | .method => do
    let (home,receiver,t) ← enterMethod
    return parentPlan true t home (constant (.object receiver)) (constant (str "method"))
  | .nullPrototype => do
    let (.method home receiver,t) ← AssignmentProperty.staticMethod initial | none
    return parentPlan true t home (constant (.object receiver)) (constant (str "x"))
  | .poisoned _ => poison strict
  | .unbound _ => beforeSuper
  | .bound => do
    let (child,h) := declare initial (some objectLayout)
    let (_,t) ← construct objectLayout child h
    return parentPlan true t child.prototype current (constant (str "x"))

def accepts (expected : Error) : Objects.Completion Bool → World → Bool
  | .typeError,_ => match expected with | .type => true | _ => false
  | .throwValue err,t => match expected with | .reference => referenceMatch t err | _ => false
  | .normal _,_ => false

def Program.run (strict : Bool) (p : Program) : Option World := do
  let plan ← p.code.plan strict
  let (exit,t) ← plan.run
  guard (accepts p.expected exit t)
  return t

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

theorem null_result {base : V} (bad : Lineage.Nullish base) (raw : V) (strict : Bool) :
    (memberPlan strict base raw).run = some (.typeError,initial) :=
  (Deletion.member_success (lhs := constant base) (idx := constant raw)
    (hooks := hooks CompoundAccess.plain) (strict := strict) (h := initial)
    rfl rfl).trans (Deletion.null_base _ _ bad _)

theorem parent_result {strict : Bool} {t : World} {home : ObjectId} {o : Object}
    (present : t.node home = some o) (self raw : V) (ops : Hooks State) :
    (parentPlan strict t home (constant self) (constant raw) ops).run =
      some (.throwValue (referenceError t).1,(referenceError t).2) :=
  Deletion.before_conversion (receiver := constant self) (index := constant raw)
    (hooks := hooks ops) (strict := strict) (h := t) rfl rfl present
end JsProof.Test262.Delete
