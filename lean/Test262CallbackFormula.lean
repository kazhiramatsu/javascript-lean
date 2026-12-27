import Test262CallbackSyntax

/-! A precedence-limited callback expression reader. Binary operands
are leaves. A negated comparison needs explicit grouping. A single
logical connective may combine two parts, evaluating left to right. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.CallbackScripts.Parser

abbrev Reader := SearchScripts.Parser.Reader
abbrev Tokens := SearchScripts.Parser.Tokens

def property : Reader Property
  | .lb :: .word id :: .rb :: xs => do
    guard (readableName id)
    return (.variableIndex id,xs)
  | xs => SearchScripts.Parser.property xs

-- The shared scalar reader also knows a few compound arithmetic
-- expressions. They must not become atomic operands here, e.g. in
-- x + Number.MAX_SAFE_INTEGER - 1 where rounding is left associative.
private def operand : Reader Operand
  | .word "Number" :: .dot :: .word "MAX_SAFE_INTEGER" :: .sign true :: _
  | .word "Math" :: .dot :: .word "pow" :: _
  | .decimal _ :: .sign true :: .word "Math" :: _ => none
  | .word "arguments" :: .dot :: .word "length" :: xs => some (.argCount,xs)
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word "toString" :: .dot ::
      .word "call" :: .lp :: .word id :: .rp :: xs => do
    guard (readableName id)
    return (.tag id,xs)
  | .word "this" :: xs => some (.receiver,xs)
  | .word "typeof" :: .word id :: xs => do
    guard (readableName id)
    return (.typeOf id,xs)
  | .word id :: xs => do
    if readableName id then
      if let some (k,tail) := property xs then return (.read id k,tail)
      return (.name id,xs)
    let (v,rest) ← SearchScripts.Parser.scalar (.word id :: xs)
    return (.scalar v,rest)
  | xs => do
    let (v,rest) ← SearchScripts.Parser.scalar xs
    return (.scalar v,rest)

private def instanceKind : String → Option Instance
  | "Number" => some .number
  | "String" => some .string
  | "Boolean" => some .boolean
  | "Array" => some .array
  | "Object" => some .object
  | "Function" => some .function
  | _ => none

private def operator : Reader Operator
  | .optional :: xs => some (.gt,xs)
  | .logical .coalesce :: xs => some (.lt,xs)
  | .equal true negate :: xs => some (.strict negate,xs)
  | .equal false negate :: xs => some (.numericEq negate,xs)
  | .sign false :: xs => some (.add,xs)
  | _ => none

private def test (xs : Tokens) : Option (Test × Tokens) := do
  let (x,rest) ← operand xs
  if let .word "instanceof" :: .word ctor :: tail := rest then
    return (.instanceOf x (← instanceKind ctor),tail)
  if let some (op,tail) := operator rest then
    let (y,more) ← operand tail
    return (.binary op x y,more)
  return (.leaf x,rest)

private def part : Reader Part
  | .bang :: .lp :: xs => do
    let (p,.rp :: tail) ← test xs | none
    return (⟨true,p⟩,tail)
  | .bang :: xs => do
    let (arg,tail) ← operand xs
    return (⟨true,.leaf arg⟩,tail)
  | .lp :: xs => do
    let (p,.rp :: tail) ← test xs | none
    return (⟨false,p⟩,tail)
  | xs => do
    let (p,tail) ← test xs
    return (⟨false,p⟩,tail)

private def combine (xs : Tokens) : Option (Formula × Tokens) := do
  let (first,tail) ← part xs
  match tail with
  | .logical .andOp :: rest =>
    let (second,more) ← part rest
    return (⟨first,some (true,second)⟩,more)
  | .logical .orOp :: rest =>
    let (second,more) ← part rest
    return (⟨first,some (false,second)⟩,more)
  | _ => return (⟨first,none⟩,tail)

def formula (xs : Tokens) : Option (Formula × Tokens) := do
  if let some pair := combine xs then return pair
  let .lp :: rest := xs | none
  let (expr,.rp :: tail) ← combine rest | none
  return (expr,tail)

end JsProof.Test262.CallbackScripts.Parser
