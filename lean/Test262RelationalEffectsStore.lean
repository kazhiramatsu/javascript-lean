import Test262BinaryOrder
import ObjectRelational
import Test262SymbolIdentity
import Test262AsyncFromSyncSyntax
import ObjectRules
import Test262GeneratorMetaRealm

/-!
A fresh ordinary realm projected to the two operands, their method objects, the inherited Object.prototype.valueOf and the observably writable global. Get on both operands precedes either conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationalEffects
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken booleanToken numberToken)
open Relational (Op)
open BinaryScript (primitiveLess)

inductive Method where
  | value | string
  deriving Repr, Lean.ToExpr

def Method.name : Method → String
  | .value => "valueOf"
  | .string => "toString"

def Method.slot : Method → Key
  | .value => Conversion.valueOfKey
  | .string => Conversion.toStringKey

inductive Visit where
  | inherited (self : ObjectId)
  | own (self : ObjectId) (m : Method)
  deriving Repr

abbrev Journal := List Visit
abbrev Store := Heap Journal
abbrev Returned := Outcome Journal V

def Method.events (i : ObjectId) : Method → Journal
  | .value => [.own i .value]
  | .string => [.inherited i,.own i .string]

/-- Marked objects have one own method each. A mixed object has both,
so the number hint must prefer its valueOf, even for a string result. -/
inductive Trial where
  | marked (first second : Method) (x y : Datum)
  | mixed (objectFirst : Bool) (value string other : Datum)
  deriving Repr, Lean.ToExpr

def Trial.left : Trial → V
  | .marked .. | .mixed true .. => .object 2
  | .mixed false _ _ other => .primitive other

def Trial.right : Trial → V
  | .marked .. => .object 3
  | .mixed true _ _ other => .primitive other
  | .mixed false .. => .object 2

def Trial.first : Trial → Datum
  | .marked _ _ x _ | .mixed true x .. => x
  | .mixed false _ _ x => x

def Trial.second : Trial → Datum
  | .marked _ _ _ y | .mixed false y .. => y
  | .mixed true _ _ y => y

def Trial.a : Trial → Method
  | .marked a .. => a
  | .mixed .. => .value

def Trial.b : Trial → Method
  | .marked _ b .. => b
  | .mixed .. => .string

def Trial.front : Trial → Journal
  | .marked a .. => a.events 2
  | .mixed true .. => [.own 2 .value]
  | .mixed false .. => []

def Trial.events (s : Trial) : Journal :=
  s.front ++ match s with
    | .marked _ b .. => b.events 3
    | .mixed true .. => []
    | .mixed false .. => [.own 2 .value]

def Trial.writes : Trial → Bool
  | .marked .. => true
  | .mixed .. => false

def Trial.global (s : Trial) (accessed : Bool) : Object :=
  {prototype := some 0
   properties := match s with
    | .marked .. => [
      (key "accessed",.data (.primitive (.flag accessed)) true true false),
      (key "obj1",.data (.object 2) true true false),
      (key "obj2",.data (.object 3) true true false)]
    | .mixed .. => [(key "object",.data (.object 2) true true false)]}

def one (m : Method) (f : ObjectId) : Object :=
  {prototype := some 0,properties := [(m.slot,.fresh (.object f))]}

def both : Object :=
  {prototype := some 0,properties := [
    (Conversion.valueOfKey,.fresh (.object 5)),(Conversion.toStringKey,.fresh (.object 6))]}

def Trial.heap (s : Trial) (accessed : Bool) (events : Journal) : Store :=
  ⟨[{properties := [hidden "valueOf" (.object 4) true]},fn 0 "" 0,
    if s.writes then one s.a 5 else both,if s.writes then one s.b 6 else {},
    fn 1 "valueOf" 0,fn 1 s.a.name 0,fn 1 s.b.name 0,s.global accessed],events⟩

def Trial.initial (s : Trial) := s.heap false []
def Trial.between (s : Trial) := s.heap s.writes s.front
def Trial.final (s : Trial) := s.heap s.writes s.events

def deny : Calls Journal := fun _ _ _ h => (.typeError,h)

def getGlobal (h : Store) (name : String) := Objects.get deny h 7 (key name) (.object 7) 1

def Trial.readLeft (s : Trial) (h : Store) : Option Returned :=
  match s with
  | .marked .. => getGlobal h "obj1"
  | .mixed true .. => getGlobal h "object"
  | .mixed false .. => some (.normal s.left,h)

def Trial.readRight (s : Trial) (h : Store) : Option Returned :=
  match s with
  | .marked .. => getGlobal h "obj2"
  | .mixed true .. => some (.normal s.right,h)
  | .mixed false .. => getGlobal h "object"

theorem reads (s : Trial) :
    s.readLeft s.initial = some (.normal s.left,s.initial) ∧
    s.readRight s.initial = some (.normal s.right,s.initial) := by
  cases s with
  | marked => exact ⟨rfl,rfl⟩
  | mixed side _ _ _ => cases side <;> exact ⟨rfl,rfl⟩

theorem global_write (a b x y log) :
    let s := Trial.marked a b x y
    JsProof.Objects.Set deny (s.heap false log) 7 (key "accessed") (.primitive (.flag true))
      (.object 7) 1 (.normal true,s.heap true log) ∧
    Get deny s.initial 7 (key "accessed") (.object 7) 1
      (.normal (.primitive (.flag false)),s.initial) ∧
    Get deny s.between 7 (key "accessed") (.object 7) 1
      (.normal (.primitive (.flag true)),s.between) ∧
    Get deny s.final 7 (key "accessed") (.object 7) 1
      (.normal (.primitive (.flag true)),s.final) :=
  ⟨set_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.RelationalEffects
