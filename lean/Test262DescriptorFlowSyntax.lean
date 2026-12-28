import Test262DescriptorBlock

/-! Only the loop's unlabelled break, a closed assert.throws callback
and a catch beginning with an exact TypeError test add continuations.
The sentinel does not mask errors from the catch block itself. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.DescriptorFlow
open DescriptorScripts (Statement Action localName)
open DescriptorScripts.Parser (Tokens Reader)

def loopHead (x : String) : Reader Values.Text
  | .word k :: .gt :: .gt :: .gt :: .text key :: .rp :: more
  | .text key :: .gt :: .gt :: .gt :: .word k :: .rp :: more => do
    guard (k == x)
    return (key,more)
  | _ => none

def loop : Reader Block
  | .word "for" :: .lp :: .word "var" :: .word x :: .word "in" :: .word obj ::
    .rp :: .lc :: .word "if" :: .lp :: xs => do
    guard (localName x && localName obj && x != obj)
    let (key,.lc :: .word flag :: .gt :: .word "true" :: .semi :: .word "break" ::
      .semi :: .rc :: .rc :: rest) ← loopHead x xs | none
    guard (localName flag && flag != x && flag != obj)
    return (.loop ⟨x,obj,key,flag⟩,rest)
  | _ => none

def prior : Nat → Tokens → Option (List Statement × Tokens)
  | _,.rc :: rest => some ([],rest)
  | 0,_ => none
  | n+1,xs => do
    let (s,after) ← DescriptorScripts.Parser.statement xs
    let (ss,rest) ← prior n after
    return (s :: ss,rest)

def avoids (name : String) : Lex.Kind → Bool
  | .word s => s != name
  | _ => true

def guarded : Reader Block
  | .word "try" :: .lc :: xs => do
    let (a,.semi :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .rp :: .semi :: .rc :: .word "catch" :: .lp :: .word x ::
      .rp :: .lc :: .word "assert" :: .lp :: .word e :: .word "instanceof" ::
      .word "TypeError" :: .rp :: .semi :: body) ← DescriptorScripts.Parser.action xs | none
    guard (localName x && x == e)
    let (post,tail) ← prior body.length body
    guard (!post.isEmpty && (body.take (body.length - tail.length)).all (avoids x))
    return (.guarded a post,tail)
  | _ => none

def actions : Nat → Tokens → Option (List Action × Tokens)
  | _,.rc :: rest => some ([],rest)
  | 0,_ => none
  | n+1,xs => do
    let (s,after) ← DescriptorScripts.Parser.action xs
    match after with
    | .semi :: more =>
      let (ss,rest) ← actions n more
      return (s :: ss,rest)
    | .rc :: rest => return ([s],rest)
    | _ => none

def finish : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: rest | .comma :: .text _ :: .rp :: .semi :: rest => some rest
  | _ => none

def invoke : Reader Block
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word kind :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (kind == "TypeError" || kind == "RangeError")
    let (directive,body) ← match xs with
      | .text name :: .semi :: rest => do
        guard (name == Assignments.ascii "use strict")
        pure (true,rest)
      | _ => some (false,xs)
    let (seq,tail) ← actions body.length body
    guard (2 ≤ seq.length && (body.take (body.length - tail.length)).all (avoids "arguments"))
    return (.invoke (kind == "RangeError") directive seq,← finish tail)
  | _ => none

-- A taken branch cannot successfully complete. Keep the entire
-- diagnostic restricted to a literal with an optional simple read.
def failIf : Reader Block
  | .word "if" :: .lp :: xs => do
    let (e,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: more) ← DescriptorScripts.Parser.expr xs | none
    match more with
    | .rp :: .semi :: .rc :: rest => return (.failIf e,rest)
    | .sign false :: .word id :: .dot :: .word _ :: .rp :: .semi :: .rc :: rest => do
      guard (localName id)
      return (.failIf e,rest)
    | _ => none
  | _ => none

end JsProof.Test262.DescriptorFlow
