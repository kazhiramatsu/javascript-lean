import Test262UnmappedSyntax

/-! Read the declaration, call and caller-side assertion together.
For the strict immediate invocation the directive has an exact spelling
and no escape sequences. All three dots of a rest parameter are adjacent. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.UnmappedScripts.Read
open DescriptorScripts

open DescriptorScripts.Parser

def dots : Lex.Tokens → Bool
  | ⟨.dot,a,_⟩ :: ⟨.dot,b,_⟩ :: ⟨.dot,c,_⟩ :: rest =>
    a+1 == b && b+1 == c && dots rest
  | _::rest => dots rest
  | [] => true

inductive Param where
  | fallback (v : Scalar)
  | rest
  | pattern

private def param : Reader (String × Param)
  | .dot :: .dot :: .dot :: .word x :: .rp :: rest => some ((x,.rest),rest)
  | .lb :: .word x :: .rb :: .rp :: rest => some ((x,.pattern),rest)
  | .word x :: .gt :: more => do
    let (v,.rp :: tail) ← SearchScripts.Parser.scalar more | none
    return ((x,.fallback v),tail)
  | _ => none

private def code : Nat → Reader (List Statement)
  | _,.rc::rest => some ([],rest)
  | 0,_ => none
  | n+1,ts => do
    let (s,tail) ← statement ts
    let (body,rest) ← code n tail
    return (s::body,rest)

private def supplied (last : Param) : Reader Last
  | .comma :: rest => do
    match last with
    | .pattern =>
      let (.array cells,.rp :: tail) ← expr rest | none
      return (.pattern cells,tail)
    | .rest =>
      let (xs,tail) ← actualList rest.length rest
      return (.rest xs,tail)
    | .fallback initial =>
      let (xs,tail) ← actualList rest.length rest
      guard (xs.length ≤ 1)
      return (.fallback initial xs.head?,tail)
  | .rp :: rest =>
    match last with
    | .fallback v => some (.fallback v none,rest)
    | .rest => some (.rest [],rest)
    | .pattern => none
  | _ => none

private def captured (out fn first : String) (ts : Tokens) : Option Program := do
  let ((second,last),.lc :: rest) ← param ts | none
  guard (localName out && localName fn && localName first && localName second)
  guard (out != fn && out != first && out != second && first != second && first != fn && second != fn)
  let (body,.word f :: .lp :: args) ← code rest.length rest | none
  guard (fn == f)
  let (head,args) ← SearchScripts.Parser.scalar args
  let (tail,.semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x ::
    .comma :: more) ← supplied last args | none
  guard (x == out)
  let (expected,[.rp,.semi]) ← SearchScripts.Parser.scalar more | none
  return .nonSimple ⟨out,first,second,head,tail,body,expected⟩

def program (ts : Lex.Tokens) : Option Program := do
  guard (contiguous ts && dots ts)
  match ArgumentScripts.Read.tokens ts with
  | .word "var" :: .word out :: .semi :: .word "function" :: .word fn :: .lp ::
    .word first :: .comma :: rest => captured out fn first rest
  | .lp :: .word "function" :: .lp :: .rp :: .lc :: .text s :: .semi :: rest => do
    guard (s == Assignments.ascii "use strict")
    return .directive (← ArgumentScripts.Read.call none (.rp :: .lc :: rest))
  | [.word "function",.word fn,.lp,.rp,.lc,.word "assert",.dot,.word "sameValue",.lp,
     .word "delete",.word "arguments",.comma,.word b,.rp,.semi,.rc,.word f,.lp,.rp,.semi] => do
    guard (localName fn && fn == f && (b == "true" || b == "false"))
    return .deletion (b == "true")
  | _ => none

end JsProof.Test262.UnmappedScripts.Read
