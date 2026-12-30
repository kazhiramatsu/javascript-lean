import Test262IntlFirstDayScalar
import Test262IntlFirstDayLex

/-!
The input and expected result are separate AST nodes.
No assertion text is used to derive a weekday mapping.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFirstDay
open Values


open PromiseMethod (Reader take)
open JsProof.Test262.Runtime (Lexeme)

inductive Expected where
  | text (value : Text)
  | ordinal (n : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

def Expected.datum : Expected → Datum
  | .text s => .text s
  | .ordinal n => .number (.ofNat n)

structure Trial where
  source : Input
  result : Expected
  deriving Repr, Lean.ToExpr

inductive Form where
  | id | option | rendered | idWeek | optionWeek
  deriving Repr, Lean.ToExpr, DecidableEq

def Form.useWeek : Form → Bool
  | .idWeek | .optionWeek => true
  | _ => false

def Form.useOption : Form → Bool
  | .id | .idWeek => false
  | _ => true

def Form.field : Form → List Lexeme
  | .idWeek | .optionWeek => [.word "getWeekInfo",.lp,.rp,.dot,.word "firstDay"]
  | .rendered => [.word "toString",.lp,.rp]
  | _ => [.word "firstDayOfWeek"]

structure Program where
  form : Form
  trials : List Trial
  deriving Repr, Lean.ToExpr

namespace Read

def operand : Reader Input
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.number n,_⟩::t => do return (.number (← Scalar.read n),t)
  | ⟨.word "#big",_⟩::⟨.number n,false⟩::t => do return (.big (← Scalar.read n),t)
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.word "Infinity",_⟩::t => some (.infinity,t)
  | ⟨.word "true",_⟩::t => some (.flag true,t)
  | ⟨.word "false",_⟩::t => some (.flag false,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::t => some (.negativeZero,t)
  | _ => none

def expected : Reader Expected
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.number n,_⟩::t => do
    guard (1 ≤ n ∧ n ≤ 7)
    return (.ordinal n,t)
  | _ => none

def rows : Nat → Reader (List Trial)
  | _,⟨.rb,_⟩::tail => some ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← operand (← take [.lb] ts)
    let (y,t) ← expected (← take [.comma] t)
    let t ← take [.rb] t
    if let some u := take [.rb] t then return ([⟨x,y⟩],u)
    let (xs,u) ← rows n (← take [.comma] t)
    return (⟨x,y⟩::xs,u)
end Read
end JsProof.Test262.IntlFirstDay
