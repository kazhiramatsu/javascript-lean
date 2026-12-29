import Test262IteratorMapped
import Test262Properties

/-! The Stage 3 drafts extend the iterator prototype for diagnostics.
The ES2025 method table and conformance profiles remain unchanged.
The methods have one required formal each under the default built-in
attribute rules in ECMA-262 §18. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposal
open Objects
open GeneratorMeta (key)
open IteratorPlan (hidden iterProto iterCtor)
open IteratorTrace (Memory)
open IteratorMapped (Read)
open IteratorShape (functionProto ordinaryFunction)

inductive Method where
  | includes | chunks | windows
  deriving DecidableEq, Lean.ToExpr, Repr

def Method.name : Method → String
  | .includes => "includes"
  | .chunks => "chunks"
  | .windows => "windows"

def ofName : String → Option Method
  | "includes" => some .includes
  | "chunks" => some .chunks
  | "windows" => some .windows
  | _ => none

theorem named (m : Method) : ofName m.name = some m := by cases m <;> rfl

def Method.entry (m : Method) : Properties.Method :=
  ⟨["Iterator","prototype"],m.name,m.name,1⟩

def table : Properties.Table :=
  [Method.includes.entry,Method.chunks.entry,Method.windows.entry]

def base : Memory := IteratorMapped.initial

def Method.id : Method → ObjectId
  | .includes => base.nodes.length
  | .chunks => base.nodes.length + 1
  | .windows => base.nodes.length + 2

def Method.node (m : Method) :=
  IteratorSurface.install ordinaryFunction m.entry m.id

def attach (o : Object) (m : Method) := o.put (key m.name) (hidden m.id)

def prototype := attach (attach (attach IteratorShape.prototypeObject .includes) .chunks) .windows

def initial : Memory :=
  let h := base.setNode iterProto prototype
  {h with nodes := h.nodes ++ [Method.includes.node,Method.chunks.node,Method.windows.node]}

def Bound (m : Method) :=
  Read initial IteratorSurface.globalId (key "Iterator") (.object iterCtor) ∧
  Read initial iterCtor (key "prototype") (.object iterProto) ∧
  Read initial iterProto (key m.name) (.object m.id) ∧
  initial.node m.id = some m.node ∧ m.node.prototype = some functionProto

theorem bound (m : Method) : Bound m := by
  cases m <;> exact ⟨IteratorPlan.static_get rfl,IteratorPlan.static_get rfl,
    IteratorPlan.static_get rfl,rfl,rfl⟩

theorem extension (m : Method) :
    (base.node iterProto).bind (fun o => o.own (key m.name)) = none ∧
    (initial.node iterProto).bind (fun o => o.own (key m.name)) = some (hidden m.id) :=
  by cases m <;> exact ⟨rfl,rfl⟩

def owner (m : Method) : Properties.Field → ObjectId
  | .method => iterProto
  | .name | .length => m.id

def attributeKey (m : Method) : Properties.Field → Key
  | .method => key m.name
  | .name => key "name"
  | .length => Assign.lengthKey

theorem attributes (m : Method) (f : Properties.Field) :
    ∃ o, initial.node (owner m f) = some o ∧
      o.own (attributeKey m f) = some ((Properties.Site.mk m.entry f).descriptor m.id) := by
  cases m <;> cases f <;> exact ⟨_,rfl,rfl⟩

theorem different (a b : Method) : a.id = b.id ↔ a = b := by
  cases a <;> cases b <;> decide

end JsProof.Test262.IteratorProposal
