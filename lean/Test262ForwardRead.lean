import Test262ForwardSyntax

/-! Parse the complete declaration, invocation, body and surrounding
Script. Numeric property edits are lowered to the descriptor vocabulary.
The formal names, captured outer bindings and callback namespace are
checked before lookup. Only the two marked occurrences of the wrapper
binding may occur in the token stream. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.ForwardScripts
open Objects

abbrev lexAll := FrameScan.lexAll

namespace Parser

abbrev Reader := SearchScripts.Parser.Reader
abbrev Tokens := SearchScripts.Parser.Tokens
abbrev Scalar := SearchScripts.Scalar

private def index : Reader Nat
  | .word "arguments" :: .lb :: .decimal i :: .rb :: tail => do
    guard (i < Arrays.maxLength)
    return (i,tail)
  | _ => none

private def descriptorKey (n : Nat) : DescriptorScripts.Expr :=
  .scalar (.constant (.whole false n))

private def descriptorValue (params : List String) (xs : Tokens) :
    Option (DescriptorScripts.Expr × Tokens) := do
  if let some (i,tail) := index xs then return (.member (.name "arguments") (descriptorKey i),tail)
  if let .word id :: tail := xs then
    if params.contains id then return (.name id,tail)
  let (v,tail) ← SearchScripts.Parser.scalar xs
  return (.scalar v,tail)

private def preparation (params : List String) : Reader DescriptorScripts.Statement
  | .word "delete" :: xs => do
    let (i,.semi :: rest) ← index xs | none
    return (.act (.delete (.name "arguments") (descriptorKey i)),rest)
  | .word "assert" :: .dot :: .word op :: .lp :: xs => do
    guard (op == "sameValue" || op == "notSameValue")
    let (x,.comma :: rest) ← descriptorValue params xs | none
    let (y,.rp :: .semi :: tail) ← descriptorValue params rest | none
    return (.same (op == "notSameValue") x y,tail)
  | .word name :: .gt :: xs => do
    guard (params.contains name)
    let (value,.semi :: tail) ← descriptorValue params xs | none
    return (.assign name value,tail)
  | xs => do
    let (i,.gt :: rest) ← index xs | none
    let (value,.semi :: tail) ← descriptorValue params rest | none
    return (.act (.write (.name "arguments") (descriptorKey i) value),tail)

private def preparations (params : List String) :
    Nat → Reader (List DescriptorScripts.Statement)
  | 0, _ => none
  | fuel+1, xs => do
    if let some (s,tail) := preparation params xs then
      let (ss,rest) ← preparations params fuel tail
      return (s :: ss,rest)
    return ([],xs)

private def operand (params : List String) (xs : Tokens) : Option (Operand × Tokens) := do
  if let some (i,tail) := index xs then return (.argument i,tail)
  if let .word id :: tail := xs then
    if params.contains id then return (.parameter id,tail)
    if FrameScripts.variableName id then return (.outer id,tail)
  let (v,tail) ← SearchScripts.Parser.scalar xs
  return (.scalar v,tail)

private def method (params : List String) : Reader Method
  | .word "Array" :: .dot :: .word "prototype" :: .dot :: .word name ::
      .dot :: .word "call" :: .lp :: .word "arguments" :: .comma :: xs => do
    if let some m := CallbackScripts.Parser.method name then
      let .word callback :: more := xs | none
      guard (CallbackScripts.callbackName callback)
      match more with
      | .rp :: tail => return (.callback m callback none,tail)
      | .comma :: tail => do
        let (arg,.rp :: rest) ← operand params tail | none
        return (.callback m callback (some arg),rest)
      | _ => none
    let search ← SearchScripts.Parser.method name
    let (needle,.rp :: tail) ← operand params xs | none
    return (.search search needle,tail)
  | _ => none

private def part (params : List String) : Reader Part
  | .bang :: xs => do
    let (op,tail) ← method params xs
    return (⟨op,.negated⟩,tail)
  | xs => do
    if let some (op,more) := method params xs then
      if let .equal true false :: rest := more then
        let (v,tail) ← SearchScripts.Parser.scalar rest
        return (⟨op,.equals v⟩,tail)
      return (⟨op,.value⟩,more)
    let (v,.equal true false :: rest) ← SearchScripts.Parser.scalar xs | none
    let (op,tail) ← method params rest
    return (⟨op,.equals v⟩,tail)

private def conjunction (params : List String) : Nat → Reader (List Part)
  | _, .semi :: .rc :: tail => some ([],tail)
  | fuel+1, .logical .andOp :: xs => do
    let (p,tail) ← part params xs
    let (rest,more) ← conjunction params fuel tail
    return (p :: rest,more)
  | _, _ => none

private def sees (name : String) : Method → Bool
  | .callback _ _ (some (.outer id)) | .search _ (.outer id) => id == name
  | _ => false

private def result (params : List String) (capture : Option String) : Reader Return
  | .word "return" :: xs => do
    let (p,more) ← part params xs
    let (ps,tail) ← conjunction params more.length more
    return (.expression p ps,tail)
  | .word "var" :: .word name :: .gt :: xs => do
    guard (FrameScripts.variableName name && !params.contains name && capture != some name)
    let (op,.semi :: .word "return" :: .word check :: .dot :: .word "length" ::
        .equal true false :: .decimal n :: .semi :: .rc :: tail) ← method params xs | none
    guard (name == check && !sees name op && n ≤ Arrays.maxLength)
    return (.expression ⟨op,.length n⟩ [],tail)
  | xs => do
    let (op,.semi :: more) ← method params xs | none
    match more with
    | .rc :: tail => return (.sequence op none,tail)
    | .word "return" :: .word name :: .semi :: .rc :: tail =>
      guard (FrameScripts.variableName name && !params.contains name)
      return (.sequence op (some name),tail)
    | _ => none

private def call (id : String) : Reader (List Scalar)
  | .word name :: .lp :: xs => do
    guard (name == id)
    DescriptorScripts.Parser.actualList xs.length xs
  | _ => none

private def endAssertion : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def invocation (id : String) : Reader (List Scalar × Caller)
  | .word "var" :: .word result :: .gt :: xs => do
    guard (FrameScripts.variableName result && result != id)
    let (args,.semi :: tail) ← call id xs | none
    return ((args,.bind result),tail)
  | .word "assert" :: .lp :: xs => do
    let (args,tail) ← call id xs
    return ((args,.truth),← endAssertion tail)
  | .word "assert" :: .dot :: .word op :: .lp :: xs => do
    guard (op == "sameValue" || op == "notSameValue")
    let (args,.comma :: more) ← call id xs | none
    let (v,tail) ← SearchScripts.Parser.scalar more
    return ((args,.same (op == "notSameValue") v),← endAssertion tail)
  | xs => do
    let (args,.semi :: tail) ← call id xs | none
    return ((args,.discard),tail)

private def wrapper : Reader (Wrapper × Caller)
  | .word "var" :: .word id :: .gt :: .word "function" :: .lp :: xs => do
    guard (FrameScripts.variableName id)
    let (params,.lc :: inside) ← DescriptorScripts.Parser.formals xs.length xs | none
    guard (params.all FrameScripts.variableName && !params.contains id)
    let (edits,more) ← preparations params (inside.length + 1) inside
    guard (edits.all (ArgumentScripts.supports params))
    let (capture,rest) ← match more with
      | .word name :: .gt :: .word "arguments" :: .semi :: more => do
        guard (FrameScripts.variableName name && !params.contains name)
        pure (some name,more)
      | _ => pure (none,more)
    let (flow,.semi :: next) ← result params capture rest | none
    let ((args,caller),tail) ← invocation id next
    return ((⟨id,⟨params,args,edits⟩,capture,flow⟩,caller),tail)
  | _ => none

private def suffix : Nat → Tokens → Option (List FrameScripts.Statement)
  | _, [] => some []
  | fuel+1, xs => do
    let (s,tail) ← FrameScripts.Parser.statement xs
    return s :: (← suffix fuel tail)
  | 0, _ => none

private def script : Nat → Tokens → Option Script
  | 0, _ => none
  | fuel+1, xs => do
    if let some ((fn,caller),tail) := wrapper xs then
      return ⟨[],fn,caller,← suffix tail.length tail⟩
    let (s,tail) ← FrameScripts.Parser.statement xs
    let rest ← script fuel tail
    return {rest with before := s :: rest.before}

def occurrence (name : String) : Lex.Kind → Bool
  | .word id => id == name
  | _ => false

def all (ts : Lex.Tokens) : Option Script := do
  let tokens := ts.map Lex.Token.kind
  let file ← script tokens.length tokens
  guard ((tokens.filter (occurrence file.wrapper.name)).length = 2)
  return file

end Parser

def parse (ts : Lex.Tokens) := Parser.all ts

end JsProof.Test262.ForwardScripts
