import Test262StringSplitPowerNumeric

/-! The limit argument is either a primitive, an ordinary object
with an own valueOf method, or a numeric expression. The object method
runs only through the split conversion path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open StringSplitOrder (Source Methods)

inductive Limit where
  | scalar (d : Datum)
  | method (d : Datum)
  | power (p : Power)
  deriving Lean.ToExpr

def returned (d : Datum) := Source.object [(Conversion.valueOfKey,.give d)]

def Limit.source : Limit → Option Source
  | .scalar d => some (.literal d)
  | .method d => some (returned d)
  | .power p => p.compute.map (fun n => .literal (.number n))

def Limit.pairs : Limit → List (Nat × Nat)
  | .power p => [(2,p.exponent)]
  | _ => []

def Accurate (engine : Engine) (ps : List (Nat × Nat)) :=
  ∀ a, a ∈ ps → ExactAt engine a.1 a.2

inductive Reduced (engine : Engine) : Limit → Source → Prop where
  | scalar : Reduced engine (.scalar d) (.literal d)
  | method : Reduced engine (.method d) (returned d)
  | power : Power.ValueAt p engine n → Reduced engine (.power p) (.literal (.number n))

theorem reduced {l : Limit} (ok : l.source = some arg)
    (good : Accurate engine l.pairs) : Reduced engine l arg := by
  cases l with
  | scalar => cases ok; exact .scalar
  | method => cases ok; exact .method
  | power p =>
    obtain ⟨x,eq,finish⟩ := Assign.map_some ok
    cases finish
    exact .power (Power.evaluated eq (good (2,p.exponent) (.head _)))

end JsProof.Test262.StringSplitPower
