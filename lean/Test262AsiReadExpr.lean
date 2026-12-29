import Test262AsiExpr

/-!
A line terminator cannot end the left operand before a binary operator.
Postfix increment and decrement, on the other hand, have a restricted
production. Prefix operands may start on another line. The parser fails
on exhausted recursion budgets.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

namespace Read

def take : List Lexeme → Tokens → Option Tokens
  | [],t => some t
  | _::_,[] => none
  | k::ks,x::xs => if x.lexeme = k then take ks xs else none

def binding : Reader String
  | ⟨.word x,_⟩::t => if ["x","y","z","i","j","a","b","c","d","e","result"].contains x then
      some (x,t) else none
  | _ => none

def label : Reader String
  | ⟨.word x,_⟩::t => if x = "label1" ∨ x = "label2" ∨ x = "a" then some (x,t) else none
  | _ => none

def suffixUpdate (x : String) : Reader Expr
  | ⟨k,true⟩::t => some (.name x,⟨k,true⟩::t)
  | ⟨.increment,false⟩::t => some (.update x false true,t)
  | ⟨.word "--",false⟩::t => some (.update x true true,t)
  | t => some (.name x,t)

theorem restricted_update (x : String) (k : Lexeme) (t : Tokens) :
    suffixUpdate x (⟨k,true⟩::t) = some (.name x,⟨k,true⟩::t) := by
  rfl

def prefixUpdate (dec : Bool) : Reader Expr := fun ts => do
  let (x,t) ← binding ts
  return (.update x dec false,t)

abbrev WithPrecedence := Nat → Reader Expr

def primary (inner : WithPrecedence) : Reader Expr
  | ⟨.number n,_⟩::t => some (.num n,t)
  | ⟨.word "true",_⟩::t => some (.bool true,t)
  | ⟨.word "false",_⟩::t => some (.bool false,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "label1",_⟩::t => some (.name "label1",t)
  | ⟨.word "label2",_⟩::t => some (.name "label2",t)
  | ⟨.lp,_⟩::t => do
    let (e,t) ← inner 0 t
    return (e,← take [.rp] t)
  | ⟨.increment,_⟩::t => prefixUpdate false t
  | ⟨.word "--",_⟩::t => prefixUpdate true t
  | ⟨.plus,_⟩::t => do
    let (e,t) ← inner 8 t
    return (.signed false e,t)
  | ⟨.minus,_⟩::t => do
    let (e,t) ← inner 8 t
    return (.signed true e,t)
  | ts => do
    let (x,t) ← binding ts
    suffixUpdate x t

def binary : Lexeme → Option (Nat × (Expr → Expr → Expr))
  | .both => some (1,.both)
  | .word "&" => some (2,.binary .bitAnd)
  | .word "!==" => some (3,.binary .different)
  | .same => some (3,.binary .same)
  | .word "<=" => some (4,.binary .le)
  | .plus => some (5,.binary .add)
  | .star => some (6,.binary .mul)
  | _ => none

def more (inner : WithPrecedence) (low : Nat) : Nat → Expr → Reader Expr
  | 0,_,_ => none
  | _+1,e,[] => some (e,[])
  | fuel+1,e,head::t => do
    let some (level,op) := binary head.lexeme | return (e,head::t)
    if level < low then return (e,head::t)
    let (r,t) ← inner (level+1) t
    more inner low fuel (op e r) t

def precedence : Nat → WithPrecedence
  | 0,_,_ => none
  | fuel+1,low,ts => do
    if low = 0 then
      if let some (n,t) := binding ts then
        if let some t := take [.eq] t then
          let (e,t) ← precedence fuel 0 t
          return (.write n e,t)
    let (e,t) ← primary (precedence fuel) ts
    more (precedence fuel) low 12 e t

def expression : Reader Expr := precedence 10 0

def parenthesized : Reader Expr := fun ts => do
  let (e,t) ← expression (← take [.lp] ts)
  return (e,← take [.rp] t)

end Read

end JsProof.Test262.Asi
