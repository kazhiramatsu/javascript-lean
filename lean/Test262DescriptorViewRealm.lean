import ObjectDescriptorViewConvert
import Test262Descriptor

/-! A projection of the intrinsic realm for fresh, ordinary names.
Prototypes, constructors, the root, and the Math and JSON objects have
distinct identities. Native errors inherit via Error.prototype. The
projection omits intrinsic string and symbol properties, private slots
and unobservable constructor payloads. The reader rejects access to
those names. Internal references start with # and cannot be declared
as Script variables in this fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.DescriptorView
open Objects
open DescriptorScripts (Store Body normalObject prototypeKey)

inductive Family where
  | object | array | date | regexp | boolean | number | string | error
  | evalError | rangeError | referenceError | syntaxError | typeError | uriError
  deriving Lean.ToExpr, Repr, DecidableEq

def families : List Family :=
  [.object,.array,.date,.regexp,.boolean,.number,.string,.error,.evalError,.rangeError,
    .referenceError,.syntaxError,.typeError,.uriError]

def Family.name : Family → String
  | .object => "Object"
  | .array => "Array"
  | .date => "Date"
  | .regexp => "RegExp"
  | .boolean => "Boolean"
  | .number => "Number"
  | .string => "String"
  | .error => "Error"
  | .evalError => "EvalError"
  | .rangeError => "RangeError"
  | .referenceError => "ReferenceError"
  | .syntaxError => "SyntaxError"
  | .typeError => "TypeError"
  | .uriError => "URIError"

def Family.proto : Family → ObjectId
  | .object => 0
  | .array => 1
  | .date => 2
  | .regexp => 3
  | .boolean => 4
  | .number => 5
  | .string => 6
  | .error => 7
  | .evalError => 8
  | .rangeError => 9
  | .referenceError => 10
  | .syntaxError => 11
  | .typeError => 12
  | .uriError => 13

def Family.ctor (f : Family) := families.length + f.proto

def Family.owner (f : Family) := "#" ++ f.name
def Family.target (f : Family) := "#." ++ f.name

def Family.base : Family → Option ObjectId
  | .object => none
  | .evalError | .rangeError | .referenceError | .syntaxError | .typeError | .uriError =>
    some Family.error.proto
  | _ => some Family.object.proto

def Family.prototype (f : Family) : Object := {prototype := f.base}

def Family.constructor (f : Family) :=
  normalObject.put prototypeKey (.data (.object f.proto) false false false)

def mathId := 2 * families.length
def jsonId := mathId + 1
def globalId := jsonId + 1

def realm : Store :=
  let globals := [("#Math", Value.object mathId),("#JSON",Value.object jsonId),
    ("#this",Value.object globalId)]
  let aliases := families.flatMap fun f =>
    [(f.owner,Value.object f.ctor),(f.target,Value.object f.proto)]
  let nodes := families.map Family.prototype ++ families.map Family.constructor ++
    [normalObject,normalObject,normalObject]
  let functions := families.map fun f => (f.ctor,Body.empty)
  ⟨nodes,{locals := globals ++ aliases,functions := functions}⟩

theorem constructor_name (f : Family) :
    DescriptorScripts.lookup realm f.owner = some (.object f.ctor) := by cases f <;> rfl

theorem prototype_name (f : Family) :
    DescriptorScripts.lookup realm f.target = some (.object f.proto) := by cases f <;> rfl

theorem projected (f : Family) : realm.node f.proto = some f.prototype ∧
    realm.node f.ctor = some f.constructor := by
  cases f <;> exact ⟨rfl,rfl⟩

theorem distinct {f g : Family} (same : f.proto = g.proto) : f = g := by
  cases f <;> cases g <;> first | rfl | cases same

theorem separates (f : Family) :
    f.proto < families.length ∧ families.length ≤ f.ctor ∧ f.ctor < mathId := by
  cases f <;> decide

theorem singletons : mathId < jsonId ∧ jsonId < globalId ∧
    realm.node mathId = some normalObject ∧ realm.node jsonId = some normalObject ∧
    realm.node globalId = some normalObject := ⟨by decide,by decide,rfl,rfl,rfl⟩

theorem absent (f : Family) (k : Objects.Properties.Field) :
    f.prototype.own k.key = none := rfl

end JsProof.Test262.DescriptorView
