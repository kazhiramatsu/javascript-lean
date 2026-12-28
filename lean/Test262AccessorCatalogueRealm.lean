import Test262IntrinsicTypeRules
import Test262GeneratorMetaRealm
import Test262Methods

/-!
The realm is a projection of initial intrinsics on data properties and [[Call]]. The existing ECMA-262 method registry supplies owner, property, name and arity. Every method receives its own object and every constructor has the ordinary prototype chain. Global parse functions share the Number method identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorCatalogue
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key Heap)
open IntrinsicType (Path Callability typeOf)

open Properties (Table standard)

abbrev Slots := List (Key × Descriptor)

/-- The physical ids refer to one common prototype graph, including shared
global functions and constructor back-pointers. -/
inductive Family where
  | object | function | boolean | number | array | string | date | math
  deriving Lean.ToExpr, DecidableEq

def Family.name : Family → String
  | .object => "Object" | .function => "Function" | .boolean => "Boolean"
  | .number => "Number" | .array => "Array" | .string => "String"
  | .date => "Date" | .math => "Math"

def Family.proto : Family → ObjectId
  | .object => 2 | .function => 3 | .boolean => 4 | .number => 5
  | .array => 6 | .string => 7 | .date => 8 | .math => 1

def Family.global (f : Family) : ObjectId := if f = .math then 1 else f.proto + 7

def Family.arity : Family → Nat
  | .date => 7
  | _ => 1

def classes := [Family.object,.function,.boolean,.number,.array,.string,.date]
def families := classes ++ [.math]

def methodStart := 18
def tables (families : List Family) : Table := families.flatMap (fun c => standard c.name)
def catalog := tables families

def firstId (f : Family) := methodStart + (tables (families.takeWhile (· != f))).length

def entries (owner : List String) : Nat → Table → Slots
  | _,[] => []
  | i,m::ms =>
    let rest := entries owner (i+1) ms
    if m.owner = owner then hidden m.key (.object i) true :: rest else rest

def methods (f : Family) (onPrototype : Bool) : Slots :=
  let owner := if onPrototype then [f.name,"prototype"] else [f.name]
  entries owner (firstId f) (standard f.name)

def numeric (x : Number) : V := .primitive (.number x)
def constant (k : String) (x : Number) : Key × Descriptor := hidden k (numeric x) false false

def numericFields : Slots :=
  [constant "MAX_VALUE" Decimal.maxValue,constant "MIN_VALUE" (.ofBits 1),
   constant "NaN" .nan,constant "NEGATIVE_INFINITY" .negInfinity,constant "POSITIVE_INFINITY" .posInfinity]

def mathFields : Slots :=
  [("E",Constants.Positive.e),("LN10",.ln10),("LN2",.ln2),("LOG2E",.log2e),
   ("LOG10E",.log10e),("PI",.pi),("SQRT1_2",.sqrtHalf),("SQRT2",.sqrt2)].map
    fun row => constant row.1 row.2.value

def prototype (f : Family) : Object :=
  let len : Slots := match f with
    | .function => GeneratorMeta.metadata "" 0
    | .string => [hidden "length" (num 0) false false]
    | .array => [hidden "length" (num 0) true false]
    | _ => []
  {prototype := if f = .object then none else some Family.object.proto,
   properties := hidden "constructor" (.object f.global) true :: len ++ methods f true}

def constructor (f : Family) : Object :=
  let fields := if f = .number then numericFields else []
  fn Family.function.proto f.name f.arity (link f.proto false :: fields ++ methods f false)

def math : Object :=
  {prototype := some Family.object.proto, properties := mathFields ++ methods .math false}

def parserBindings : Slots :=
  (methods .number false).filter fun row => row.1 == key "parseInt" || row.1 == key "parseFloat"

def global : Object :=
  {prototype := some Family.object.proto,
   properties := [constant "NaN" .nan,constant "Infinity" .posInfinity,hidden "undefined" .undef false false,
     hidden "isNaN" (.object 16) true,hidden "isFinite" (.object 17) true] ++ parserBindings ++
     families.map (fun f => hidden f.name (.object f.global) true)}

def realm : Heap Unit :=
  ⟨[global,math] ++ classes.map prototype ++ classes.map constructor ++
    [fn 3 "isNaN" 1,fn 3 "isFinite" 1] ++
    catalog.map (fun m => fn 3 m.name m.length),()⟩

def callable (i : ObjectId) := i == 3 || i ≥ 9

theorem roles (f : Family) :
    realm.node f.global = some (if f = .math then math else constructor f) ∧
    callable f.global = decide (f ≠ .math) ∧
    (f ≠ .math → realm.node f.proto = some (prototype f)) ∧
    callable f.proto = decide (f = .function) := by
  cases f <;> first
    | exact ⟨rfl,rfl,fun _ => rfl,rfl⟩
    | exact ⟨rfl,rfl,fun bad => False.elim (bad rfl),rfl⟩

theorem parsing_shared :
    global.own (key "parseInt") = (constructor .number).own (key "parseInt") ∧
    global.own (key "parseFloat") = (constructor .number).own (key "parseFloat") := ⟨rfl,rfl⟩

end JsProof.Test262.AccessorCatalogue
