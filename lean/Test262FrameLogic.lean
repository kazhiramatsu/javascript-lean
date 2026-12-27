import Test262FrameSyntax

/-! The callback reader admits one binary operator per test, grouped
negation and short-circuit conjunction. Complex arithmetic is never
treated as an atomic operand. No callback can install a coercion hook. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.FrameScripts.Parser
open Objects Values

abbrev Reader := SearchScripts.Parser.Reader
abbrev Tokens := SearchScripts.Parser.Tokens

def prototype : String → Option ObjectId
  | "Object" => some ArrayScripts.objectProto
  | "Function" => some ArrayScripts.functionProto
  | "Array" => some ArrayScripts.arrayProto
  | "Number" => some SearchScripts.Intrinsic.numberProto.id
  | "String" => some SearchScripts.Intrinsic.stringProto.id
  | "Boolean" => some SearchScripts.Intrinsic.booleanProto.id
  | "Date" => some Brand.date.prototype
  | "RegExp" => some Brand.regexp.prototype
  | "Error" => some Brand.error.prototype
  | "RangeError" => some Brand.rangeError.prototype
  | "EvalError" => some Brand.evalError.prototype
  | _ => none

def field (s : String) : Option Key :=
  if s == "res" || s == "threshold" then some (.string (Assignments.ascii s)) else none

def simple : Reader SearchScripts.Property
  | .dot :: .word "length" :: xs => some (.key Assign.lengthKey,xs)
  | .dot :: .word name :: xs => do return (.key (← field name),xs)
  | .lb :: .word id :: .rb :: xs => do
    guard (readable id)
    return (.variableIndex id,xs)
  | xs => SearchScripts.Parser.property xs

private def property : Reader Property
  | .lb :: .word "arguments" :: .lb :: .decimal n :: .rb :: .rb :: xs => do
    guard (n < Arrays.maxLength)
    return (.arg n,xs)
  | xs => do
    let (p,tail) ← simple xs
    return (.simple p,tail)

private def subject : Reader Subject
  | .word "arguments" :: .lb :: .decimal n :: .rb :: xs => do
    guard (n < Arrays.maxLength)
    return (.arg n,xs)
  | .word "arguments" :: xs => some (.arguments,xs)
  | .word "this" :: xs => some (.receiver,xs)
  | .word "eval" :: xs => some (.evaluator,xs)
  | .word "Math" :: xs => some (.intrinsic .math,xs)
  | .word "JSON" :: xs => some (.intrinsic .json,xs)
  | .word id :: xs => if readable id then some (.name id,xs) else none
  | _ => none

private def operand : Reader Operand
  | .word "Number" :: .dot :: .word "MAX_SAFE_INTEGER" :: .sign true :: _
  | .word "Math" :: .dot :: .word "pow" :: _
  | .decimal _ :: .sign true :: .word "Math" :: _ => none
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word "toString" :: .dot ::
      .word "call" :: .lp :: xs => do
    let (s,.rp :: tail) ← subject xs | none
    return (.tag s,tail)
  | .word "typeof" :: xs => do
    let (s,tail) ← subject xs
    return (.typeOf s,tail)
  | xs => do
    if let some (s,tail) := subject xs then
      if let .dot :: .word "valueOf" :: .lp :: .rp :: rest := tail then
        return (.valueOf s,rest)
      if let some (p,rest) := property tail then return (.read s p,rest)
      return (.subject s,tail)
    let (v,tail) ← SearchScripts.Parser.scalar xs
    return (.scalar v,tail)

private def operator : Reader CallbackScripts.Operator
  | .optional :: xs => some (.gt,xs)
  | .logical .coalesce :: xs => some (.lt,xs)
  | .equal true negate :: xs => some (.strict negate,xs)
  | .equal false negate :: xs => some (.numericEq negate,xs)
  | .sign false :: xs => some (.add,xs)
  | _ => none

private def test (xs : Tokens) : Option (Test × Tokens) := do
  let (x,rest) ← operand xs
  if let .word "instanceof" :: .word ctor :: tail := rest then
    return (.instanceOf x (← prototype ctor),tail)
  if let some (op,tail) := operator rest then
    let (y,more) ← operand tail
    return (.binary op x y,more)
  return (.leaf x,rest)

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

private def parts : Nat → Reader (List Part)
  | fuel+1, .logical .andOp :: xs => do
    let (p,rest) ← part xs
    let (ps,tail) ← parts fuel rest
    return (p :: ps,tail)
  | _, xs => some ([],xs)

private def combine (xs : Tokens) : Option (Formula × Tokens) := do
  let (p,rest) ← part xs
  let (ps,tail) ← parts rest.length rest
  return (⟨p,ps⟩,tail)

def formula (xs : Tokens) : Option (Formula × Tokens) := do
  if let some pair := combine xs then return pair
  let .lp :: rest := xs | none
  let (e,.rp :: tail) ← combine rest | none
  return (e,tail)

def allocation : Reader Allocation
  | .word "new" :: .word "Date" :: .lp :: .decimal 0 :: .rp :: xs => some (.branded .date,xs)
  | .word "new" :: .word "RegExp" :: .lp :: .rp :: xs => some (.branded .regexp,xs)
  | .word "new" :: .word "Error" :: .lp :: .rp :: xs => some (.branded .error,xs)
  | .word "new" :: .word "RangeError" :: .lp :: .rp :: xs => some (.branded .rangeError,xs)
  | .word "new" :: .word "EvalError" :: .lp :: .rp :: xs => some (.branded .evalError,xs)
  | .word "new" :: .word "foo" :: .lp :: .rp :: xs => some (.child,xs)
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: xs => some (.routine 0,xs)
  | .word "function" :: .lp :: .word "a" :: .comma :: .word "b" :: .rp :: .lc ::
      .word "return" :: .word "a" :: .sign false :: .word "b" :: .semi :: .rc :: xs =>
    some (.routine 2,xs)
  | _ => none

private def result (xs : Tokens) : Option (ResultExpr × Tokens) := do
  if let some (e,tail) := formula xs then return (.value e,tail)
  if let some (a,tail) := allocation xs then return (.fresh a,tail)
  let (a,tail) ← SearchScripts.Parser.term xs
  match a with
  | .box _ | .emptyObject | .emptyArray | .builtin _ | .symbol _ => return (.fresh (.plain a),tail)
  | _ => none

private def terminal : Reader Body
  | .word "return" :: .semi :: xs => some (.finish .empty,xs)
  | .word "return" :: .rc :: xs => some (.finish .empty,.rc :: xs)
  | .word "return" :: xs => do
    let (e,tail) ← result xs
    return (.finish e,← CallbackScripts.Parser.endOp tail)
  | .word id :: .question :: xs => do
    guard (variableName id)
    return (.increment id,← CallbackScripts.Parser.endOp xs)
  | .word id :: .gt :: xs => do
    guard (variableName id)
    let (e,tail) ← formula xs
    return (.assign id e,← CallbackScripts.Parser.endOp tail)
  | _ => none

private def body : Nat → Bool → Reader Body
  | 0, _, _ => none
  | _+1, false, .rc :: tail => some (.skip,tail)
  | fuel+1, false, xs => do
    let (first,tail) ← body fuel true xs
    if let .rc :: rest := tail then return (first,rest)
    let (more,rest) ← body fuel false tail
    return (.seq first more,rest)
  | fuel+1, true, .lc :: xs => body fuel false xs
  | fuel+1, true, .word "if" :: .lp :: xs => do
    let (test,.rp :: tail) ← formula xs | none
    let (yes,after) ← body fuel true tail
    if let .word "else" :: rest := after then
      let (no,ending) ← body fuel true rest
      return (.branch test yes no,ending)
    return (.branch test yes .skip,after)
  | _+1, true, xs => terminal xs

private def parameter : Reader String
  | .word id :: xs => if variableName id then some (id,xs) else none
  | _ => none

def callback : Reader Callback
  | .lp :: xs => do
    let (params,.lc :: rest) ← SearchScripts.Parser.args parameter xs.length xs | none
    guard params.Nodup
    let (code,tail) ← body (2*rest.length+1) false rest
    return (⟨params,code⟩,tail)
  | _ => none

end JsProof.Test262.FrameScripts.Parser
