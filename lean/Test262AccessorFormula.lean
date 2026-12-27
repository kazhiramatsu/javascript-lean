import Test262AccessorBounds

/-! Expressions in callbacks consume at most one binary operation per
operand group. An inclusive comparison takes a variable and a decimal
integer literal only. No repeated lookup can invoke a property getter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.AccessorScripts.Parser
open Objects Values CallbackScripts

private def operand : Reader Operand
  | .word "this" :: xs => some (.receiver,xs)
  | .word "typeof" :: .word id :: xs => do
    guard (localName id)
    return (.typeOf id,xs)
  | .word "arguments" :: .dot :: .word "length" :: xs => some (.argCount,xs)
  | .word "Number" :: .dot :: .word "MAX_SAFE_INTEGER" :: .sign true :: _
  | .word "Math" :: .dot :: .word "pow" :: _
  | .decimal _ :: .sign true :: .word "Math" :: _ => none
  | xs => do
    if let .word id :: rest := xs then
      if localName id then
        if let some (k,tail) := property rest then return (.read id k,tail)
        return (.name id,rest)
    let (s,tail) ← SearchScripts.Parser.scalar xs
    return (.scalar s,tail)

private def binary : Reader Operator
  | .optional :: tail => some (.gt,tail)
  | .logical .coalesce :: tail => some (.lt,tail)
  | .equal true negate :: tail => some (.strict negate,tail)
  | .equal false negate :: tail => some (.numericEq negate,tail)
  | .sign false :: tail => some (.add,tail)
  | _ => none

private def typeofProperty : Reader CallbackScripts.Test
  | .word "typeof" :: .word id :: xs => do
    guard (localName id)
    let (k,.equal true neg :: .text text :: tail) ← property xs | none
    guard (text == Assignments.ascii "undefined")
    return (.binary (.strict neg) (.read id k) (.scalar (.constant .undef)),tail)
  | _ => none

private def test (xs : Tokens) : Option (CallbackScripts.Test × Tokens) := do
  if let some pair := typeofProperty xs then return pair
  let (x,more) ← operand xs
  if let some (op,rest) := binary more then
    let (y,tail) ← operand rest
    return (.binary op x y,tail)
  return (.leaf x,more)

private def part : Reader Part
  | .bang :: .lp :: xs => do
    let (p,.rp :: tail) ← test xs | none
    return (⟨true,p⟩,tail)
  | .bang :: xs => do
    let (v,tail) ← operand xs
    return (⟨true,.leaf v⟩,tail)
  | .lp :: xs => do
    let (p,.rp :: tail) ← test xs | none
    return (⟨false,p⟩,tail)
  | xs => do
    let (p,tail) ← test xs
    return (⟨false,p⟩,tail)

private def combine (xs : Tokens) : Option (CallbackScripts.Formula × Tokens) := do
  if let .word id :: .word op :: .decimal n :: tail := xs then
    if op == ">=" || op == "<=" then
      guard (localName id && n < 10^20)
      return (bound (op == ">=") id n,tail)
  let (left,more) ← part xs
  if let .logical .andOp :: rest := more then
    let (right,tail) ← part rest
    return (⟨left,some (true,right)⟩,tail)
  return (⟨left,none⟩,more)

def formula (xs : Tokens) : Option (CallbackScripts.Formula × Tokens) := do
  if let some pair := combine xs then return pair
  let .lp :: rest := xs | none
  let (e,.rp :: tail) ← combine rest | none
  return (e,tail)

end JsProof.Test262.AccessorScripts.Parser
