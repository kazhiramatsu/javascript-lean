import Test262FunctionBuiltinPrototypeWalk

/-! Represent the initial constructor/prototype links without conflating
them with the internal [[Prototype]] pointers. Reserve the existing
ErrorIdentity range. The six other pairs start beyond that range. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinPrototype
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)

inductive Tag where
  | object | function | array | string | boolean | number | date | pattern
  | error (kind : ErrorIdentity.Kind)
  deriving Repr, Lean.ToExpr, DecidableEq

def Tag.name : Tag → String
  | .object => "Object"
  | .function => "Function"
  | .array => "Array"
  | .string => "String"
  | .boolean => "Boolean"
  | .number => "Number"
  | .date => "Date"
  | .pattern => "RegExp"
  | .error k => k.name

def Tag.id : Tag → ObjectId
  | .object => 2
  | .function => 3
  | .error k => ErrorIdentity.Target.here.ctor k
  | .array => 24
  | .string => 26
  | .boolean => 28
  | .number => 30
  | .date => 32
  | .pattern => 34

def Tag.proto : Tag → ObjectId
  | .object => 0
  | .function => 1
  | k => k.id + 1

def roots : List Tag := [.object,.function,.array,.string,.boolean,.number,.date,.pattern]
def native := ErrorIdentity.standard.map Tag.error
def constructors := roots ++ native

def link := key "prototype"
def back := key "constructor"
def classNode (slot : ObjectId) : Object :=
  {prototype:=some 1,properties:=[(link,.data (.object slot) false false false)]}
def protoNode (slot : ObjectId) (p : Option ObjectId := some 0) : Object :=
  {prototype:=p,properties:=[(back,.data (.object slot) true false true)]}

def realm : Store :=
  ⟨[protoNode 2 none,protoNode 3,classNode 0,classNode 1,{},{}] ++
    ErrorIdentity.Target.here.nodes ++
    [classNode 25,protoNode 24,classNode 27,protoNode 26,classNode 29,protoNode 28,
     classNode 31,protoNode 30,classNode 33,protoNode 32,classNode 35,protoNode 34],()⟩

def RoundTrip (t : Tag) :=
  Get FunctionSurface.call realm t.id link (.object t.id) 1 (.normal (.object t.proto),realm) ∧
  Get FunctionSurface.call realm t.proto back (.object t.proto) 1 (.normal (.object t.id),realm) ∧
  (t.proto = 1 ↔ t = .function)

theorem native_slot (k : ErrorIdentity.Kind) :
    realm.node (Tag.error k).id = some (ErrorIdentity.Target.here.functionObject k) ∧
    realm.node (Tag.error k).proto = some (ErrorIdentity.Target.here.prototypeObject k) := by
  cases k with
  | basic f => cases f <;> exact ⟨rfl,rfl⟩
  | aggregate | suppressed => exact ⟨rfl,rfl⟩

theorem roundtrip (t : Tag) : RoundTrip t := by
  cases t with
  | error k =>
    obtain ⟨a,b⟩ := native_slot k
    refine ⟨⟨_,.own a rfl,.data⟩,⟨_,.own b rfl,.data⟩,?_⟩
    cases k with
    | basic f => cases f <;> decide
    | aggregate | suppressed => decide
  | _ => exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,by decide⟩

end JsProof.Test262.FunctionBuiltinPrototype
