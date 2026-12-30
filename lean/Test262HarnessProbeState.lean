import Test262HarnessSelf
import Test262DescriptorHelperRules

/-!
Initial receivers for propertyHelper.js. Script this denotes the global
object in both modes. Its Object property starts writable, non-enumerable
and configurable. Local properties go through ToPropertyDescriptor and
DefineOwnProperty. An array literal retains the array brand in the heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessProbe
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (lex Read)

inductive Attribute where
  | writable | enumerable | configurable
  deriving Lean.ToExpr

def Attribute.field : Attribute → Objects.Properties.Field
  | .writable => .writable
  | .enumerable => .enumerable
  | .configurable => .configurable

structure Setting where
  attr : Attribute
  enabled : Bool
  value : Option Nat
  deriving Lean.ToExpr

def Setting.descriptor (s : Setting) : Object :=
  let d := normalObject.put s.attr.field.key (.fresh (flag s.enabled))
  match s.value with
  | some n => d.put (key "value") (.fresh (.primitive (.number (.ofNat n))))
  | none => d

inductive Base where
  | localObject (symbol : Bool) (spec : Setting)
  | globalObject (config : Bool)
  | array (members : List Nat)
  deriving Lean.ToExpr

structure Frame where
  h : Store
  id : ObjectId
  name : Key

def asValue : Key → V
  | .string s => .primitive (.text s)
  | .symbol n => .symbol n

def Frame.own (s : Frame) : Option Descriptor := do
  (← s.h.node s.id).own s.name

def define (h : Store) (i : ObjectId) (k : Key) (d : Object) : Option Frame := do
  let (j,t) := h.allocate d
  let (.normal _,u) ← DescriptorScripts.defineSingle t false (.object i) (asValue k)
    (.object j) | none
  guard (!u.extra.invalid)
  return ⟨u,i,k⟩

def Base.init : Base → Option Frame
  | .localObject symbol spec =>
    let (i,h) := DescriptorScripts.fresh.allocate normalObject
    if symbol then
      let k := Key.symbol h.extra.symbols
      let t := { h with extra := { h.extra with symbols := h.extra.symbols + 1 } }
      define t i k spec.descriptor
    else define h i (key "a") spec.descriptor
  | .globalObject config =>
    let (o,h) := DescriptorScripts.fresh.allocate normalObject
    let k := key "Object"
    let (i,t) := h.allocate (normalObject.put k (.data (.object o) true false true))
    let d := normalObject.put (key "configurable") (.fresh (flag config))
    define t i k (d.put (key "value") (.fresh (.object o)))
  | .array members => do
    let cells := members.map fun n => some (SearchScripts.Scalar.constant (.whole false n))
    let (.normal (.object i),h) ← DescriptorScripts.array DescriptorScripts.fresh cells | none
    return ⟨h,i,Assign.lengthKey⟩

theorem defined {h i k d s} (ok : define h i k d = some s) :
    ∃ j t v, h.allocate d = (j,t) ∧ s.id = i ∧ s.name = k ∧
      DescriptorScripts.defineSingle t false (.object i) (asValue k) (.object j) =
        some (.normal v,s.h) ∧ s.h.extra.invalid = false := by
  unfold define at ok
  obtain ⟨⟨r,u⟩,app,last⟩ := unpack ok
  cases r with
  | normal v =>
    obtain ⟨_,good,done⟩ := unpack last
    cases done
    exact ⟨_,_,_,rfl,rfl,rfl,app,by
      have ok := guarded good
      cases f : u.extra.invalid with
      | false => rfl
      | true => rw [f] at ok; cases ok⟩
  | _ => cases last

end JsProof.Test262.HarnessProbe
