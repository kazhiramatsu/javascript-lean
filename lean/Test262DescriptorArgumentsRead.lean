import Test262DescriptorSyntax

/-! Immediately invoked functions with a single escape of arguments.
Neither the formal environment nor the function object has another path
to the caller in this fragment. A binding may not shadow the receiver
of the assignment. The Script grammar rejects a newline after return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts.Parser

def formals : Nat → Reader (List String)
  | _, .rp :: rest => some ([],rest)
  | n+1, .word id :: xs => do
    guard (localName id)
    match xs with
    | .rp :: rest => return ([id],rest)
    | .comma :: more => do
      let (params,rest) ← formals n more
      guard (!params.contains id)
      return (id::params,rest)
    | _ => none
  | _,_ => none

def actualList : Nat → Reader (List Scalar)
  | _, .rp :: rest => some ([],rest)
  | n+1, xs => do
    let (v,tail) ← SearchScripts.Parser.scalar xs
    match tail with
    | .rp :: rest => return ([v],rest)
    | .comma :: more => do
      let (vs,rest) ← actualList n more
      return (v::vs,rest)
    | _ => none
  | _,_ => none

def invocationTail : Reader (List Scalar)
  | .rp :: .lp :: args => actualList args.length args
  | .lp :: args => do
    let (vs,.rp :: rest) ← actualList args.length args | none
    return (vs,rest)
  | _ => none

private def closeFunction : Reader (List Scalar)
  | .semi :: .rc :: xs | .rc :: xs => invocationTail xs
  | _ => none

def returnedArguments : Reader Expr
  | .lp :: xs => do
    let (_,.lc :: .word "return" :: .word "arguments" :: more) ← formals xs.length xs | none
    let (actual,rest) ← closeFunction more
    return (.actuals actual,rest)
  | _ => none

def capturedArguments : Reader Statement
  | .word name :: .lp :: xs => do
    guard (localName name)
    let (params,.lc :: .word id :: .gt :: .word "arguments" :: more) ← formals xs.length xs | none
    guard (localName id && id != name && !params.contains id)
    let (actual,.semi :: rest) ← closeFunction more | none
    return (.assign id (.actuals actual),rest)
  | _ => none

end JsProof.Test262.DescriptorScripts.Parser
