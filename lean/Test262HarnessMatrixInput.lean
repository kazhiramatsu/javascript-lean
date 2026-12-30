import Test262HarnessRestore

/-!
checkDesc receives a new descriptor literal. Each reset in its body
uses the same literal. Expected objects are evaluated independently and
may request a subset of its fields. Field evaluation respects source
order, and a renamed field still reads the original source key.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessMatrix
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame Attribute)
open HarnessRestore (install verifyWith Probed)
open DescriptorScripts (readKey)

structure Row where
  enumerable : Bool
  writable : Bool
  configurable : Bool
  configFirst : Bool
  deriving Lean.ToExpr

def Row.descriptor (r : Row) : Object :=
  let d := normalObject.put (key "enumerable") (.fresh (flag r.enumerable))
  let w := Descriptor.fresh (flag r.writable)
  let c := Descriptor.fresh (flag r.configurable)
  if r.configFirst then (d.put (key "configurable") c).put (key "writable") w
  else (d.put (key "writable") w).put (key "configurable") c

structure Copy where
  destination : Attribute
  source : Attribute
  deriving Lean.ToExpr

inductive Projection where
  | whole
  | fields (value : Option Text) (first : Copy) (second : Option Copy)
  deriving Lean.ToExpr

structure Body where
  symbol : Bool
  assignValue : Bool
  requests : List Projection
  deriving Lean.ToExpr

def Body.name (b : Body) := HarnessRestore.keyOf b.symbol

structure Program where
  body : Body
  rows : List Row
  deriving Lean.ToExpr

def beginRow (b : Body) (r : Row) : ObjectId × Store :=
  let h : Store := if b.symbol then ⟨[{}],{symbols := 2}⟩ else DescriptorScripts.fresh
  h.allocate r.descriptor

def copyField (d : ObjectId) (h : Store) (acc : Object) (p : Copy) :
    Option (Object × Store) := do
  let (v,t) ← readKey h d p.source.field.key
  return (acc.put p.destination.field.key (.fresh v),t)

def project (d : ObjectId) (h : Store) : Projection → Option (Object × Store)
  | .whole => do return (← h.node d,h)
  | .fields value first second => do
    let o := match value with
      | none => normalObject
      | some v => normalObject.put (key "value") (.fresh (.primitive (.text v)))
    let (a,t) ← copyField d h o first
    match second with
    | some next => copyField d t a next
    | none => return (a,t)

theorem copied {d h acc p o u} (ok : copyField d h acc p = some (o,u)) :
    ∃ v, readKey h d p.source.field.key = some (v,u) ∧
      o = acc.put p.destination.field.key (.fresh v) := by
  unfold copyField at ok
  obtain ⟨⟨v,t⟩,hit,eq⟩ := unpack ok
  cases eq
  exact ⟨v,hit,rfl⟩

end JsProof.Test262.HarnessMatrix
