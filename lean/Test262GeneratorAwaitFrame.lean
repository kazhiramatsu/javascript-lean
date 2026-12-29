import Test262LiteralMethodInvoke
import Test262GeneratorMetaCreate

/-!
A synchronous function expression inside a static block creates
its own parameter grammar. No admitted body reads super. The shared
frame registry's home is consequently inert. Here the function is a
standalone closure with a prototype, never installed as an object
literal method. The base constructor uses a nonwritable prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorAwait
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (fn generatorBase functionProto link prototypeObject)
open LiteralMethod (initial read save record globalId)

abbrev World := LiteralMethod.Store

inductive Form where
  | ordinary | generator | base
  deriving Repr, DecidableEq, Lean.ToExpr

def Form.ofStar (star : Bool) : Form := if star then .generator else .ordinary

def Form.star : Form → Bool
  | .generator => true
  | _ => false

structure Layout where
  prototype : ObjectId
  id : ObjectId
  heap : World

def reserve (h : World) (kind : Form) (name : String) (arity : Nat)
    (strict : Bool) (body : LiteralMethod.Body) : Layout :=
  let (p,t) := h.allocate (if kind.star then prototypeObject else StaticArrow.shell)
  let parent := if kind.star then generatorBase else functionProto
  let (i,u) := t.allocate (fn parent name arity [link p (kind != .base)])
  let t := if kind.star then u else u.setNode p (StaticArrow.proto i)
  let code : LiteralMethod.Closure LiteralMethod.Body :=
    ⟨p,LiteralMethod.kind kind.star,strict,arity,body⟩
  ⟨p,i,{t with extra := {t.extra with methods := (i,code)::t.extra.methods}}⟩

theorem allocated (h : World) (kind name arity strict body) :
    let f := reserve h kind name arity strict body
    f.heap.extra.events = h.extra.events ∧
    f.heap.extra.names = h.extra.names ∧
    LiteralMethod.retrieve f.id f.heap.extra.methods =
      some ⟨f.prototype,LiteralMethod.kind kind.star,strict,arity,body⟩ := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · cases kind <;> rfl
  · cases kind <;> rfl
  · cases kind <;> rw [reserve] <;> exact ite_eq_left rfl

def usingFrame (f : Layout) (kind : Form) : Option (V × World) := do
  match kind with
  | .base =>
    let .object proto ← LiteralMethod.value f.heap f.id (key "prototype") | none
    let (receiver,h) := f.heap.allocate {prototype := some proto}
    let (.primitive .undef,t) ← LiteralMethod.call h f.id (.explicit receiver) [] false | none
    return (.object receiver,t)
  | _ => LiteralMethod.call f.heap f.id .absent [] kind.star

def identity (strict : Bool) (arg : V) : Option V := do
  let f := reserve initial .ordinary "foo" 1 strict (.identity false)
  let (v,t) ← LiteralMethod.call f.heap f.id .absent [arg] false
  guard (decide (t.extra.events = [.body]))
  return v

theorem applied (strict : Bool) (arg : V) : identity strict arg = some arg := by
  rfl

end JsProof.Test262.GeneratorAwait
