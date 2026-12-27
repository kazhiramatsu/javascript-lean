import Test262DeleteScriptSetup

/-!
Expression values and References are separate. Only an explicit
GetValue uses the current binding or reads through the prototype chain.
Deleting a value still requires normal evaluation of the operand.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteScript
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target ctx)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

abbrev Ref := Deletion.Operand Record
abbrev ResultRef := Option (Ref × World)
abbrev ResultValue := Option (V × World)

def value (v : V) (h : World) : ResultRef := some (.value v,h)

def getValue (strict : Bool) (h : World) : Ref → ResultValue
  | .value v => some (v,h)
  | .binding owner name => do
    let c := { ctx strict "" with name }
    let (.normal (_,v),t) ← Objects.Compound.Env.read c h (some owner) | none
    return (v,t)
  | .property base raw => do
    let (.normal (_,v),t) ← Objects.Compound.Property.read CompoundAccess.plain h (base,raw) | none
    return (v,t)
  | _ => none

def localRef (strict : Bool) (x : String) (h : World) : ResultRef := do
  let c := ctx strict x
  let (.normal ref,t) ← Objects.Compound.Env.resolve c h scope | none
  match ref with
  | none => return (.unresolvable c.name,t)
  | some r => return (.binding r c.name,t)

def Index.get (strict : Bool) (h : World) : Index → ResultValue
  | .fixed v => some (v,h)
  | .binding x => do
    let (.normal v,t) ← AssignmentVariable.read strict x h | none
    return (v,t)

def usable : V → Bool
  | .primitive (.text s) =>
    ["prop","x","y","b","red","green","blue","prototype","E","1","2"].any
      fun n => decide (GeneratorMeta.ascii n = s)
  | .primitive (.number _) => true
  | _ => false

def member (strict : Bool) (x : String) (k : Index) (h : World) : ResultRef := do
  let (.normal (.object base),t) ←
    (if x == "this" then constant (.object global) else AssignmentVariable.read strict x) h
    | none
  let (name,u) ← k.get strict t
  guard (usable name)
  return (.property (.object base) name,u)

def convert (h : World) (v : V) : Operator → Option V
  | .discard => some .undef
  | .kind => some (ObjectBox.typeof h v)
  | .negate => some (flag (!ObjectBox.truth v))
  | .complement => do
    let .primitive (.flag b) := v | none
    return .primitive (.number (Number.ofInt (if b then -2 else -1)))
  | .minus => do
    let .primitive (.number n) := v | none
    return .primitive (.number n.negate)
  | .plus => do
    let .primitive (.number _) := v | none
    return v

def applyUnary (strict : Bool) (op : Operator) (ref : Ref) (h : World) : ResultRef := do
  if let .kind := op then
    if let .unresolvable _ := ref then return (.value (str "undefined"),h)
  let (v,t) ← getValue strict h ref
  return (.value (← convert t v op),t)

def Expr.evaluate (strict : Bool) : Expr → World → ResultRef
  | .name x,h => localRef strict x h
  | .member x k,h => DeleteScript.member strict x k h
  | .text s i,h => some (.property (.primitive (.text s)) (num i),h)
  | .literal v,h => value v h
  | .object pairs,h => let (v,t) := ObjectBox.literalObject h pairs; value v t
  | .construct ctor,h => do
    let (v,t) ← DeleteScript.construct strict ctor h
    value v t
  | .call,h => do
    let (v,t) ← DeleteScript.call strict h
    value v t
  | .unary op arg,h => do
    let (ref,t) ← arg.evaluate strict h
    applyUnary strict op ref t
  | .remove arg,h => do
    let (ref,t) ← arg.evaluate strict h
    let (.normal b,u) ← Deletion.apply DeleteOrdinary.hooks strict t ref | none
    value (flag b) u
  | .either left right,h => do
    let (ref,t) ← left.evaluate strict h
    let (x,u) ← getValue strict t ref
    if ObjectBox.truth x then return (.value x,u)
    let (other,w) ← right.evaluate strict u
    let (y,z) ← getValue strict w other
    value y z

def Expr.result (strict : Bool) (e : Expr) (h : World) : ResultValue := do
  let (ref,t) ← e.evaluate strict h
  getValue strict t ref

def Expr.rhs (strict : Bool) (e : Expr) : Expression State := fun h => do
  let (v,t) ← e.result strict h
  return (.normal v,t)
end JsProof.Test262.DeleteScript
