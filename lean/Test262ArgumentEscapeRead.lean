import Test262ArgumentEscapeSyntax

/-! Both branches consume the complete token stream, including the
throw expressions. The scanner checks the no-line-terminator restrictions
on return, throw and postfix increment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape.Read
open Objects DescriptorScripts

open Values DescriptorScripts.Parser

private def small (n : Nat) := decide (n ≤ Arrays.maxLength)

private def args : Nat → Reader (List Nat)
  | 0,_ => none
  | _+1, .rp :: rest => some ([],rest)
  | _+1, .decimal n :: .rp :: rest => do
    guard (small n)
    return ([n],rest)
  | fuel+1, .decimal n :: .comma :: xs => do
    guard (small n)
    let (ns,rest) ← args fuel xs
    return (n::ns,rest)
  | _,_ => none

private def loopTail (name : String) : Tokens → Bool
  | [.word "throw",.word "new",.word "Test262Error",.lp,
     .text _,.sign false,.word a,.sign false,.text _,.sign false,.word b,
     .sign false,.text _,.sign false,.lp,.word c,.sign false,.decimal 1,.rp,
     .rp,.semi,.rc] => a == name && b == name && c == name
  | _ => false

private def test (f i : String) : Tokens → Option (List Nat)
  | .word "if" :: .lp :: .word call :: .lp :: xs => do
    guard (call == f)
    let (as',.lb :: .word key :: .rb :: .equal true true :: .lp ::
      .word offset :: .sign false :: .decimal 1 :: .rp :: .rp :: tail) ← args 64 xs | none
    guard (key == i && offset == i && loopTail i tail)
    return as'
  | _ => none

private def loop (f : String) : Tokens → Option Program
  | .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal lo :: .semi ::
    .word j :: .logical .coalesce :: .decimal hi :: .semi ::
    .word k :: .question :: .rp :: .lc :: xs => do
    guard (localName i && i != f && i == j && i == k && small lo && small hi)
    return .loop ⟨lo,hi,← test f i xs⟩
  | _ => none

private def failMessage (x : String) : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
    .text _ :: .sign false :: .word y :: .sign false :: .text _ :: .rp :: .semi :: rest => do
    guard (y == x)
    return rest
  | _ => none

private def simpleMessage : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
    .text _ :: .rp :: .semi :: rest => some rest
  | _ => none

private def condition (f : String) : Reader (List Nat)
  | .word "if" :: .lp :: .lp :: .word "new" :: .word ctor :: .lp :: xs => do
    guard (ctor == f)
    let (ns,.rp :: rest) ← args 64 xs | none
    return (ns,rest)
  | _ => none

private def deletion (x : String) : Reader Nat
  | .word "if" :: .lp :: .word "delete" :: .word y :: .lb :: .decimal i :: .rb ::
    .equal true true :: .word "true" :: .rp :: tail => do
    guard (x == y && i < Arrays.maxLength)
    return (i,← simpleMessage tail)
  | _ => none

private def lastCheck (x : String) : Tokens → Option (Nat × Nat)
  | .word "if" :: .lp :: .word y :: .lb :: .decimal i :: .rb ::
    .equal true false :: .decimal unexpected :: .rp :: tail => do
    guard (x == y && i < Arrays.maxLength && small unexpected)
    let [] ← simpleMessage tail | none
    return (i,unexpected)
  | _ => none

private def construction (x f : String) (marker : Text) (xs : Tokens) : Option Program := do
  let (as',.dot :: .word "length" :: .equal true true :: .decimal n :: .rp :: tail)
    ← condition f xs | none
  let (bs,.lb :: .decimal i :: .rb :: .equal true true :: .decimal wanted :: .rp :: more)
    ← condition f (← failMessage x tail) | none
  guard (small n && i < Arrays.maxLength && small wanted)
  let .word "var" :: .word y :: .gt :: .word "new" :: .word ctor :: .lp :: rest
    ← failMessage x more | none
  guard (ctor == f && localName y && y != x && y != f)
  let (cs,.semi :: us) ← args 64 rest | none
  let (j,vs) ← deletion y us
  let (k,bad) ← lastCheck y vs
  return .construct ⟨marker,as',n,bs,i,wanted,cs,j,k,bad⟩

private def body (x : String) (marker : Text) : Tokens → Option Program
  | .word "function" :: .word f :: .lp :: .rp :: .lc ::
    .word "this" :: .dot :: .word "constructor" :: .dot :: .word "prototype" ::
    .dot :: .word "arguments" :: .gt :: .word y :: .semi ::
    .word "return" :: .word "arguments" :: .semi :: .rc :: rest => do
    guard (localName f && x != f && x == y)
    construction x f marker rest
  | _ => none

def program : Tokens → Option Program
  | .word "function" :: .word f :: .lp :: .rp :: .lc ::
    .word "return" :: .word "arguments" :: .semi :: .rc :: rest => do
    guard (localName f)
    loop f rest
  | .word "var" :: .word x :: .gt :: .text marker :: .semi :: tail => do
    guard (localName x)
    body x marker tail
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := program (ts.map Lex.Token.kind)

end JsProof.Test262.ArgumentEscape.Read
