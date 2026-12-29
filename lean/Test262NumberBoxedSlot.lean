import Test262NumberHooksRealm
import Test262BoxedBrand

/-!
Distinguish omitted Number arguments from explicit undefined. Allocate the receiver, read the inherited valueOf and unbox only a matching own internal slot. Each independent expression uses its own projection. No Number wrapper is coerced as a truthy object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberBoxed
open JsProof.Values JsProof.Objects
open NumberHooks (V)

open BoxedBrand (Method Slots)

inductive Arg where
  | zero | nan | null | undef | bool (value : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Arg.value : Arg → Datum
  | .zero => .number .posZero
  | .nan => .number .nan
  | .null => .null
  | .undef => .undef
  | .bool b => .flag b

def Arg.number : Arg → Number
  | .zero | .null | .bool false => .posZero
  | .nan | .undef => .nan
  | .bool true => .ofNat 1

def codec : Strings.Codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩

theorem Arg.converted (a : Arg) :
    codec.asNumber (.primitive a.value) = some (.normal a.number) := by
  cases a with
  | bool b => cases b <;> rfl
  | _ => rfl

inductive Box where
  | number (argument : Option Arg)
  | boolean (value : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Box.payload : Box → Datum
  | .number none => .number .posZero
  | .number (some a) => .number a.number
  | .boolean b => .flag b

def Box.result : Box → Number
  | .number none => .posZero
  | .number (some a) => a.number
  | .boolean b => (Arg.bool b).number

def Box.method : Box → Method
  | .number _ => .numberValue
  | .boolean _ => .booleanValue

abbrev Memory := Heap Unit
def inert : Calls Unit := fun _ _ _ h => (.typeError,h)
def proto : Object := NumberHooks.empty.put Conversion.valueOfKey (.data (.object 2) true false true)
def origin : Memory := ⟨[{},proto,NumberHooks.empty],()⟩
def instanceObject : Object := {prototype:=some 1}
def placed := (origin.allocate instanceObject).2
def Box.slots (b : Box) : Slots := [(3,b.payload)]

def conversion (b : Box) : Conversion.Operations Unit where
  get h i k := Objects.get inert h i k (.object i) h.nodes.length
  callable _ f := decide (f = .object 2)
  call h f self args :=
    if f = .object 2 then some (BoxedBrand.invoke b.method b.slots self args,h) else none

def ops (b : Box) : Strings.Ops Unit where
  codec := codec
  conversion := conversion b
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

def Extracted (b : Box) :=
  BoxedBrand.ThisValue b.method.family b.slots (.object 3) b.payload

theorem Box.extract (b : Box) : Extracted b := by
  refine .boxed (BoxedBrand.private_slot [] _ _) ?_
  cases b with
  | number a => cases a <;> rfl
  | boolean => rfl

theorem own_data (b : Box) :
    origin.node 3 = none ∧ placed.node 3 = some instanceObject ∧
    Get inert placed 3 Conversion.valueOfKey (.object 3) 4 (.normal (.object 2),placed) ∧
    Extracted b ∧ BoxedBrand.invoke b.method b.slots (.object 3) [] = .normal (.primitive b.payload) := by
  refine ⟨rfl,rfl,get_iff.mpr rfl,b.extract,?_⟩
  rw [BoxedBrand.branded b.extract]
  cases b <;> rfl

def Unboxed (b : Box) (n : Number) :=
  Extracted b ∧ Strings.Coerced (ops b) placed (.object 3) .number codec.asNumber (.normal n,placed)

theorem unboxed (b : Box) : Unboxed b b.result := by
  refine ⟨b.extract,Strings.coerce_iff.mp ?_⟩
  cases b with
  | number a => cases a <;> rfl
  | boolean v => cases v <;> rfl

theorem unboxed_iff : Unboxed b n ↔ b.result = n := by
  constructor
  · intro ok
    have eq := (Strings.coerce_iff.mpr (unboxed b).2).symm.trans
      (Strings.coerce_iff.mpr ok.2)
    cases eq
    rfl
  · rintro rfl
    exact unboxed b

end JsProof.Test262.NumberBoxed
