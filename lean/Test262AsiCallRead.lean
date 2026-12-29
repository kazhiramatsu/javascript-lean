import Test262AsiCallSyntax

/-!
CallExpression and MemberExpression bind before multiplication
and addition. Return and throw have different restricted productions.
The parser consumes all tokens, including dead code.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

namespace Call

namespace Read
open Asi.Read (take failure)

def atom (sub : Sub) : Reader Term
  | ⟨.number n,_⟩::t => some (.num n,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "typeof",_⟩::t => do
    let (x,u) ← name t
    -- Only this comparison fragment supports the unary operator.
    let ⟨.word "!==",_⟩::_ := u | none
    return (.typ x,u)
  | ⟨.lp,_⟩::t => do
    let (e,u) ← sub 0 t
    return (e,← take [.rp] u)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.empty,t)
  | ⟨.lc,_⟩::t => do
    let (x,u) ← name t
    let (value,u) ← sub 0 (← take [.colon] u)
    return (.record x value,← take [.rc] u)
  | ⟨.word "new",_⟩::t => do
    return (.constructed,← take [.word "Object",.lp,.rp] t)
  | ⟨.word "function",_⟩::t =>
    match name t with
    | some (x,u) => fn sub (some x) u
    | none => fn sub none t
  | t => do
    let (x,u) ← name t
    return (.name x,u)

def arg (sub : Sub) : Reader (Option Term)
  | ⟨.rp,_⟩::t => some (none,t)
  | t => do
    let (e,u) ← sub 0 t
    return (some e,← take [.rp] u)

/-- A call or property access must extend the current expression, even
    when the opening parenthesis or the property is on the next line. -/
def suffix (sub : Sub) : Nat → Term → Reader Term
  | 0,_,_ => none
  | fuel+1,base,⟨.lp,_⟩::t => do
    let (v,u) ← arg sub t
    suffix sub fuel (.invoke base v) u
  | fuel+1,base,⟨.dot,_⟩::t => do
    let (x,u) ← name t
    suffix sub fuel (.field base x) u
  | _+1,base,ts => some (base,ts)

theorem call_unchanged (sub fuel base t) :
    suffix sub fuel base (⟨.lp,true⟩::t) = suffix sub fuel base (⟨.lp,false⟩::t) := by
  cases fuel <;> rfl

theorem field_unchanged (sub fuel base t) :
    suffix sub fuel base (⟨.dot,true⟩::t) = suffix sub fuel base (⟨.dot,false⟩::t) := by
  cases fuel <;> rfl

theorem cannot_stop (line rest) : finish .expression (⟨.lp,line⟩::rest) = none := by
  cases line <;> rfl

def infixOp : Lexeme → Option (Nat × Bool)
  | .plus => some (1,false)
  | .star => some (2,true)
  | _ => none

def binary (sub : Sub) (min : Nat) : Nat → Term → Reader Term
  | 0,_,_ => none
  | _+1,e,[] => some (e,[])
  | fuel+1,e,x::xs => do
    let some (priority,times) := infixOp x.lexeme | return (e,x::xs)
    if priority < min then return (e,x::xs)
    let (right,t) ← sub (priority+1) xs
    binary sub min fuel (.arithmetic times e right) t

def expression : Nat → Sub
  | 0,_,_ => none
  | fuel+1,min,t => do
    let (first,t) ← atom (expression fuel) t
    let (base,t) ← suffix (expression fuel) 8 first t
    binary (expression fuel) min 10 base t

abbrev value := expression 16 0

def vars : Nat → Reader (List (String × Term) × End)
  | 0,_ => none
  | fuel+1,ts => do
    let (x,t) ← name ts
    let (v,t) ← value (← take [.eq] t)
    if let some t := take [.comma] t then
      let ((items,stop),u) ← vars fuel t
      return (((x,v)::items,stop),u)
    let (stop,u) ← finish .expression t
    return (([(x,v)],stop),u)

def compare (ts : Tokens) : Option (Line × Tokens) := do
  let (left,t) ← value (← take [.lp] ts)
  let (right,t) ← value (← take [.word "!=="] t)
  let t ← take [.rp] t
  let (block,t) := match take [.lc] t with
    | some u => (true,u)
    | none => (false,t)
  let (.failure message stop,u) ← failure (← take [.word "throw"] t) | none
  let rest ← if block then take [.rc] u else some u
  return (.compare left right message stop,rest)

def line : Reader Line
  | ⟨.word "var",_⟩::t => do
    let ((vs,r),t) ← vars 10 t
    return (.vars vs r,t)
  | ⟨.word "function",_⟩::t => do
    let (x,t) ← name t
    let (f,u) ← fn (expression 16) none t
    return (.define x f,u)
  | ⟨.word "if",_⟩::t => compare t
  | ⟨.lc,_⟩::_ | ⟨.str _,_⟩::_ => none
  | ts => do
    if let some (x,t) := name ts then
      if let some t := take [.eq] t then
        let (e,t) ← value t
        let (stop,t) ← finish .expression t
        return (.assign x e stop,t)
    let (e,t) ← value ts
    let (stop,t) ← finish .expression t
    return (.expr e stop,t)

def lines : Nat → Tokens → Option Script
  | _,[] => some []
  | 0,_::_ => none
  | fuel+1,t => do
    let (s,u) ← line t
    return s :: (← lines fuel u)
end Read

def parse (ts : Tokens) : Option Script := do
  guard (!ts.isEmpty)
  Read.lines 16 ts

end Call

end JsProof.Test262.Asi
