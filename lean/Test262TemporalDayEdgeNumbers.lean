import ObjectTemporalDayEdgeAdjust
import Test262TemporalInvalidLex
import Test262TemporalRoundGuardData
import Test262TemporalPrecisionRead

/-!
Keep the BigInt sign, multiplication and exponentiation distinct. A sign is not a valid left operand for exponentiation. Only adjacent asterisks form the power token. The exponent bound limits replay cost.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag)
open GeneratorMeta (key V)

abbrev Tokens := TemporalLex.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'*'::'*'::cs => do
    return ⟨.js (.word "#pow"),line⟩ :: (← scan n false cs)
  | n+1,line,c::cs => do
    if let some (a,t) := TemporalInvalid.big c cs then
      return ⟨.big a,line⟩ :: (← scan n false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan n next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan n false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported fixed-zone expression"

inductive Expr where
  | literal (n : Nat)
  | neg (e : Expr)
  | power (base exponent : Nat)
  | product (a b : Expr)
  deriving Lean.ToExpr

def Expr.value : Expr → Int
  | .literal n => n
  | .neg e => -e.value
  | .power a n => (a : Int) ^ n
  | .product a b => a.value * b.value

inductive Evaluates : Expr → Int → Prop
  | literal (n) : Evaluates (.literal n) n
  | neg {e v} : Evaluates e v → Evaluates (.neg e) (-v)
  | power (a n) : Evaluates (.power a n) ((a : Int) ^ n)
  | product {l r x y} : Evaluates l x → Evaluates r y → Evaluates (.product l r) (x*y)

theorem evaluated (e : Expr) : Evaluates e e.value := by
  induction e with
  | literal => exact .literal _
  | neg _ h => exact .neg h
  | power => exact .power _ _
  | product _ _ l r => exact .product l r

def big : Reader Nat
  | ⟨.big n,_⟩::ts => some (n,ts)
  | _ => none

def factor : Reader Expr := fun ts => do
  if let some t := take [.minus] ts then
    let (a,t) ← big t
    return (.neg (.literal a),t)
  let (a,t) ← big ts
  if let some u := take [.word "#pow"] t then
    let (b,u) ← big u
    guard (b ≤ 64)
    return (.power a b,u)
  return (.literal a,t)

def product : Reader Expr := fun ts => do
  let (e,t) ← factor ts
  if let some u := take [.star] t then
    let (b,u) ← factor u
    return (.product e b,u)
  return (e,t)

def expression : Reader Expr := fun ts => do
  if let some t := take [.minus,.lp] ts then
    let (x,t) ← product t
    return (.neg x,← take [.rp] t)
  product ts

end JsProof.Test262.TemporalDayEdge
