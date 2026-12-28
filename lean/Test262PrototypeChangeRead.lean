import Test262PrototypeChangeSyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChange
open DescriptorScripts.Parser (Reader Tokens)
open DescriptorScripts (localName)

abbrev lexAll := SearchScripts.lexAll

def finish : Tokens → Option Tokens
  | .comma :: .text _ :: .rp :: .semi :: rest | .rp :: .semi :: rest => some rest
  | _ => none

def command : Reader Action
  | .lc :: _ => none
  | ts => do
    let (cmd,.semi :: more) ← operation ts | none
    match cmd with
    | .invoke .. | .legacyCall .. | .assign .. | .prevent .. => return (cmd,more)
    | _ => none

def item : Reader Item
  | .word "var" :: .word x :: .semi :: rest => do
    guard (localName x)
    return (.declare x none,rest)
  | .word "var" :: .word x :: .gt :: ts => do
    guard (localName x)
    let (rhs,.semi :: more) ← operation ts | none
    return (.declare x (some rhs),more)
  | .word x :: .gt :: ts => do
    guard (localName x)
    let (rhs,.semi :: more) ← operation ts | none
    return (.write x rhs,more)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (cmd,.comma :: rest) ← operation ts | none
    let (v,tail) ← readAtom rest
    return (.same cmd v,← finish tail)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" ::
    .comma :: .word "function" :: .lp :: .rp :: .lc :: body => do
    let (cmd,.rc :: rest) ← command body | none
    return (.throws cmd,← finish rest)
  | .word "assert" :: .lp :: .bang :: .word "Object" :: .dot :: .word "prototype" ::
    .dot :: .word "hasOwnProperty" :: .dot :: .word "call" :: .lp :: .word x ::
    .comma :: .text key :: .rp :: ts => do
    guard (localName x && ordinaryName key)
    return (.absent x key,← finish ts)
  | .word "try" :: .lc :: .word "let" :: .lc :: .rc :: .gt :: ts => do
    let (d,.semi :: .rc :: .word "catch" :: .lp :: .word name :: .rp :: .lc ::
      .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ ::
      .rp :: .semi :: .rc :: more) ← literal ts | none
    guard (localName name)
    return (.binding d,more)
  | ts => do
    let (cmd,rest) ← command ts
    return (.effect cmd,rest)

def statements : Nat → Tokens → Option (List Item)
  | _,[] => some []
  | n+1,ts => do
    let (cmd,more) ← item ts
    return cmd :: (← statements n more)
  | 0,_ => none

def parse (ts : Lex.Tokens) := statements (ts.length+1) (ts.map Lex.Token.kind)

end JsProof.Test262.PrototypeChange
