import Test262GeneratorMethodSyntax

/-!
The three yield productions are distinguished using the original line
bit. A line terminator after yield excludes both an operand and a star.
A line terminator after the star does not exclude its operand.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

namespace Read

def emptyValue : Scalar := .leaf (.value .undef)

def index (ts : Tokens) : Option (Nat × Tokens) := do
  let (i,tail) ← num (← take [.word "arguments",.lb] ts)
  guard (i < 16)
  return (i,← take [.rb] tail)

def operand (ts : Tokens) : Option (Operand × Tokens) := do
  if let some (v,tail) := scalar ts then return (.value v,tail)
  if let some (i,tail) := index ts then return (.slot i,tail)
  let (x,tail) ← name ts
  return (.name x,tail)

def scalarExpr (ts : Tokens) : Option (Scalar × Tokens) := do
  let (x,ts) ← operand ts
  if let some rest := take [.plus] ts then
    let (y,tail) ← operand rest
    return (.add x y,tail)
  return (.leaf x,ts)

def right (ts : Tokens) : Scalar × Tokens :=
  if returnLine ts then (emptyValue,ts)
  else (scalarExpr ts).getD (emptyValue,ts)

def pauseAfter (ts : Tokens) : Option (Pause × Tokens) := do
  if returnLine ts then return (.single emptyValue,ts)
  if let some rest := take [.star] ts then
    let (x,tail) ← name rest
    return (.delegate x,← take [.lp,.rp] tail)
  if let some rest := take [.word "yield"] ts then
    let (rhs,tail) := right rest
    return (.nested rhs,tail)
  let (rhs,tail) := right ts
  return (.single rhs,tail)

theorem no_operand_after_line {ts} (line : returnLine ts = true) :
    pauseAfter ts = some (.single emptyValue,ts) := by
  rw [pauseAfter,line]
  rfl

theorem nested_after_line {ts} (line : returnLine ts = true) :
    right ts = (emptyValue,ts) := by
  rw [right,line]
  rfl

def pause (ts : Tokens) : Option (Pause × Tokens) := do
  pauseAfter (← take [.word "yield"] ts)

def grouped (ts : Tokens) : Option (Pause × Tokens) := do
  let (p,rest) ← pause (← take [.lp] ts)
  return (p,← take [.rp] rest)

def expression (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (p,tail) := grouped ts then
    if let some rest := take [.question] tail then
      let (y,rest) ← pause rest
      let (n,rest) ← pause (← take [.colon] rest)
      return (.branch p y n,rest)
    if let some rest := take [.plus] tail then
      let (q,tail) ← grouped rest
      return (.add p q,tail)
    return (.group p,tail)
  if let some (p,tail) := pause ts then
    if let some rest := take [.comma] tail then
      let (q,tail) ← pause rest
      return (.comma p q,tail)
    return (.pause p,tail)
  let (e,tail) ← scalarExpr ts
  return (.scalar e,tail)

def lineBeforeNumber : Tokens → Bool
  | ⟨.number _,true⟩::_ => true
  | _ => false

def plain (ts : Tokens) : Option (Action × Tokens) := do
  if let some tail := take [.word "return"] ts then
    if let some rest := endStmt tail then return (.returned (.scalar emptyValue),rest)
    if lineBeforeNumber tail then return (.returned (.scalar emptyValue),tail)
    guard (!returnLine tail)
    let (e,tail) ← expression tail
    return (.returned e,← endStmt tail)
  if let some rest := take [.word "yield"] ts then
    if lineBeforeNumber rest then return (.eval (.pause (.single emptyValue)),rest)
  let (e,tail) ← expression ts
  return (.eval e,← endStmt tail)
end Read
end JsProof.Test262.GeneratorMethod
