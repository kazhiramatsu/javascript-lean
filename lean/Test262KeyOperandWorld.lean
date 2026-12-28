import ObjectStringHintKey
import Test262DecimalOptions
import Test262KeyIteration
import Test262IntrinsicOwnMaterialize
import ObjectDefineOwn
import ObjectToDescriptor

/-! A fresh realm projection. All source objects have data properties.
Only the two fallback methods can be invoked during a key conversion.
Their receiver, execution order, marker writes and allocations survive
both a normal return and failure to produce a primitive. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyOperand
open Objects
open Values (Datum Text Number)

abbrev V := Objects.Value

inductive ResultExpr where
  | datum (v : Datum)
  | record
  | array (v : Datum)
  deriving Repr, Lean.ToExpr

structure Body where
  mark : Option String
  result : ResultExpr
  deriving Repr, Lean.ToExpr

inductive FieldValue where
  | scalar (v : Datum)
  | function (b : Body)
  deriving Repr, Lean.ToExpr

inductive Setup where
  | record (x : String) (fields : List (Text × FieldValue))
  | marker (x : String)
  | closure (x : String)
  | inherit (target parent : String)
  | construct (x ctor : String)
  | write (x : String) (key : Text) (b : Body)
  deriving Repr, Lean.ToExpr

structure State where
  data : List (String × ObjectId) := []
  constructors : List (String × ObjectId) := []
  flags : List (String × Bool) := []
  functions : List (ObjectId × Body) := []
  calls : List (ObjectId × ObjectId) := []

abbrev World := Heap State
def proto : ObjectId := 0
def hasOwnId : ObjectId := 3

def empty (p : ObjectId) : Object := { prototype := some p }
def hasOwnKey := BoundInvocation.key "hasOwnProperty"

def initial : World :=
  let builtin (id : ObjectId) : Descriptor := .data (.object id) true false true
  let root : Object := { properties := [(Conversion.toStringKey,builtin 1),
    (Conversion.valueOfKey,builtin 2),(hasOwnKey,builtin hasOwnId)] }
  ⟨[root,empty proto,empty proto,empty proto,Arrays.build (some proto) 0 []],{}⟩

def render : Datum → Option Text
  | .text s => some s
  | .number n => NumberText.render n
  | .null => some (Assignments.ascii "null")
  | .undef => some (Assignments.ascii "undefined")
  | .flag b => some (Assignments.ascii (if b then "true" else "false"))
  | .big _ => none

def evaluate (h : World) : ResultExpr → V × World
  | .datum v => (.primitive v,h)
  | .record =>
    let (i,s) := h.allocate (empty proto)
    (.object i,s)
  | .array v =>
    let (i,s) := h.allocate (Arrays.build (some 4) 1 [some (.primitive v)])
    (.object i,s)

def log (h : World) (fn receiver : ObjectId) : World :=
  { h with extra := { h.extra with calls := h.extra.calls ++ [(fn,receiver)] } }

def mark (h : World) : Option String → World
  | none => h
  | some x => { h with extra := { h.extra with flags := (x,true) :: h.extra.flags } }

def invoke (h : World) (fn receiver : ObjectId) : Option (Outcome State V) := do
  let t := log h fn receiver
  if fn == 1 then return (.normal (.primitive (.text (Assignments.ascii "[object Object]"))),t)
  if fn == 2 then return (.normal (.object receiver),t)
  let b ← h.extra.functions.lookup fn
  let (v,s) := evaluate (mark t b.mark) b.result
  return (.normal v,s)

def noAccessors : Calls State := fun _ _ _ h => (.typeError,h)

def ops : Conversion.Operations State where
  get := fun h i k => Objects.get noAccessors h i k (.object i) h.nodes.length
  callable := fun h v => match v with
    | .object i => i == 1 || i == 2 || (h.extra.functions.lookup i).isSome
    | _ => false
  call := fun h fn v args => match fn,v,args with
    | .object f,.object receiver,[] => invoke h f receiver
    | _,_,_ => none

def lookup (h : World) (i : ObjectId) (k : Key) : Option V := do
  let (.normal x,_) ← ops.get h i k | none
  return x

theorem invocation {h t : World} {fn receiver : ObjectId} {answer}
    (ok : invoke h fn receiver = some (answer,t)) :
    t.extra.calls = h.extra.calls ++ [(fn,receiver)] := by
  unfold invoke at ok
  split at ok
  · cases ok;rfl
  split at ok
  · cases ok;rfl
  obtain ⟨⟨m,r⟩,_,yes⟩ := Objects.Assign.bind_some_iff.mp ok
  cases m <;> cases r <;> cases yes <;> rfl

end JsProof.Test262.KeyOperand
