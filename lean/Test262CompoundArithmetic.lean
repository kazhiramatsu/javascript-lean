import Test262CompoundNumbers
import Test262ObjectBox

/-!
Primitive arithmetic and unmodified Boolean, Number and String wrappers.
GetMethod(@@toPrimitive), ordinary valueOf lookup and receiver checks
use the heap produced by evaluation of the RHS. Only data-property
lookups are enabled here. Unsupported inputs propagate absence.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Compound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions Arithmetic)
open ObjectBox (World State Brand lookup put)

def number : Datum → Option Number
  | .number n => some n
  | .null => some (.ofNat 0)
  | .undef => some .nan
  | .flag b => some (.ofNat (if b then 1 else 0))
  | .text s => NumericText.toNumber s
  | .big _ => none

def numeric : V → Option (Objects.Completion V)
  | .symbol _ => some .typeError
  | .object _ => none
  | .primitive (.big i) => some (.normal (.primitive (.big i)))
  | .primitive x => do return .normal (.primitive (.number (← number x)))

def numericOperands (op : Binary) (a b : V) : Option (Objects.Completion V) := do
  let left ← numeric a
  let .normal x := left | return left
  let right ← numeric b
  let .normal y := right | return right
  match x,y with
  | .primitive (.big _),.primitive (.number _) | .primitive (.number _),.primitive (.big _) =>
    return .typeError
  | .primitive (.number i),.primitive (.number j) =>
    return .normal (.primitive (.number (← ArithmeticNumber.run i j op)))
  | _,_ => none

def concatenate (x y : V) : Option (Objects.Completion V) := do
  if let .symbol _ := x then return .typeError
  let left ← ObjectBox.text x
  if let .symbol _ := y then return .typeError
  let right ← ObjectBox.text y
  return .normal (.primitive (.text (left ++ right)))

def compute (op : Binary) (x y : V) : Option (Objects.Completion V) := do
  if op = .add then
    match x,y with
    | .primitive (.text _),_ | _,.primitive (.text _) => return ← concatenate x y
    | _,_ => pure ()
  numericOperands op x y

def valueOf (h : World) (method receiver : V) (args : List V) :
    Option (Outcome State V) := do
  guard args.isEmpty
  let .object i := receiver | none
  let wrapped ← ObjectBox.wrapped h i
  let brand ← ObjectBox.wrapperType wrapped
  guard (decide (method = .object brand.method))
  return (.normal wrapped,h)

def conversion : Conversion.Operations State where
  get h i k := do return (.normal (← ObjectBox.read h i k),h)
  callable h | .object i => ObjectBox.callable h i
             | _ => false
  call := valueOf

def arithmetic : Arithmetic State :=
  { conversion, symbol := 11, numeric, compute }

def calculate := Objects.Compound.calculate arithmetic

theorem checked_receiver {h : World} {method receiver : V} {args : List V}
    {out : Outcome State V} (ok : valueOf h method receiver args = some out) :
    ∃ i v b, args = [] ∧ receiver = .object i ∧ ObjectBox.wrapped h i = some v ∧
      ObjectBox.wrapperType v = some b ∧ method = .object b.method ∧ out = (.normal v,h) := by
  cases args with
  | cons => cases ok
  | nil =>
    cases receiver with
    | object i =>
      change (do
        let wrapped ← ObjectBox.wrapped h i
        let brand ← ObjectBox.wrapperType wrapped
        guard (decide (method = .object brand.method))
        return (Objects.Completion.normal wrapped,h)) = some out at ok
      obtain ⟨v,w,rest⟩ := unpack ok
      obtain ⟨b,brand,rest⟩ := unpack rest
      obtain ⟨_,m,done⟩ := unpack rest
      cases done
      exact ⟨i,v,b,rfl,rfl,w,brand,of_decide_eq_true (guarded m),rfl⟩
    | _ => cases ok

theorem add_text {x y : Text} :
    compute .add (.primitive (.text x)) (.primitive (.text y)) =
      some (.normal (.primitive (.text (x ++ y)))) := rfl

theorem left_to_right {h t : World} {lhs rhs result : V} {op : Binary}
    (ok : calculate op h lhs rhs = some (.normal result,t)) :
    ∃ x y u, Objects.Compound.Converted arithmetic op h lhs (.normal x,u) ∧
      Objects.Compound.Converted arithmetic op u rhs (.normal y,t) ∧
      compute op x y = some (.normal result) :=
  Objects.Compound.successful_calculation ok
end JsProof.Test262.Compound
