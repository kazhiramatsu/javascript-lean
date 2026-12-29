import Test262LengthOperandTwice
import ObjectDefineProperty
import ObjectCollectDescriptors

/-! A fresh array and data descriptor expressions. The value can point
at a method-bearing ordinary object or at a child created with an empty
constructor. A descriptor can itself inherit value from another record. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 10000
namespace JsProof.Test262.LengthOperand
open Objects
open KeyOperand (V State World)
open Values (Text Datum)

def rangeProto : ObjectId := 5
def target : ObjectId := 6
def initial : World :=
  let h := (KeyOperand.initial.allocate (KeyOperand.empty KeyOperand.proto)).2
  (h.allocate (Arrays.build (some 4) 0 [])).2

theorem initial_length :
    (initial.node target).bind Arrays.lengthOf = some (0,true) ∧
    initial.node rangeProto = some (KeyOperand.empty KeyOperand.proto) := by
  exact ⟨rfl,rfl⟩

inductive Operand where
  | literal (v : Datum)
  | reference (x : String)
  | record (fields : List (Text × KeyOperand.FieldValue))
  deriving Repr, Lean.ToExpr

inductive Attr where
  | inlineData (arg : Operand)
  | named (x : String)
  deriving Repr, Lean.ToExpr

inductive Setup where
  | localInit (s : KeyOperand.Setup)
  | descriptor (x : String) (arg : Operand)
  | define (x : String) (arg : Operand)
  deriving Repr, Lean.ToExpr

def value (h : World) : Operand → Option (V × World)
  | .literal v => some (.primitive v,h)
  | .reference x => do return (.object (← h.extra.data.lookup x),h)
  | .record fields => do
    let (i,s) := h.allocate (KeyOperand.empty KeyOperand.proto)
    return (.object i,← KeyOperand.fields i s fields)

def insert (h : World) (i : ObjectId) (k : Key) (v : V) : Option World := do
  let o ← h.node i
  guard ((o.own k).isNone)
  return h.setNode i (o.put k (.fresh v))

def attributes (h : World) : Attr → Option (ObjectId × World)
  | .named x => do return (← h.extra.data.lookup x,h)
  | .inlineData arg => do
    let (i,t) := h.allocate (KeyOperand.empty KeyOperand.proto)
    let (v,s) ← value t arg
    return (i,← insert s i Objects.Properties.Field.value.key v)

def prepareOne (h : World) : Setup → Option World
  | .localInit one => KeyOperand.initializeOne h one
  | .descriptor x arg => do
    let (i,s) ← attributes h (.inlineData arg)
    return KeyOperand.bindObject s x i
  | .define x arg => do
    let i ← h.extra.data.lookup x
    let (j,t) ← attributes h (.inlineData arg)
    let (.normal _,s) ← Objects.Properties.defineProperty .object KeyOperand.hooks t t.nodes.length
      (.object i) Objects.Properties.Field.value.key (.object j) | none
    return s

def arguments (h : World) (many : Bool) (a : Attr) : Option (ObjectId × World) := do
  if !many then return ← attributes h a
  let (i,t) := h.allocate (KeyOperand.empty KeyOperand.proto)
  let (j,s) ← attributes t a
  return (i,← insert s i Assign.lengthKey (.object j))

theorem inserted {h i k v s} (ok : insert h i k v = some s) :
    ∃ o, h.node i = some o ∧ o.own k = none ∧ s.node i = some (o.put k (.fresh v)) := by
  unfold insert at ok
  obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨clear,eq⟩ := DescriptorScripts.guard_then.mp rest
  cases eq
  cases lookup : o.own k with
  | none => exact ⟨o,hit,lookup,Heap.node_setNode hit _⟩
  | some d => rw [lookup] at clear;cases clear

end JsProof.Test262.LengthOperand
