import Test262RegExpSourceRun
import Test262RegExpUnicodeScan

/-! Only a descriptor snapshot of the intrinsic source getter is
admitted. The local arguments object exists inside the ordinary
assertion callback. A captured symbol must resolve to the unique
declaration in the Script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSource
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)
open RegexpFlagAccess (Receiver)

structure Binding where
  name : String
  symbol : Option String

def fresh (s : String) := Realm.scriptIdentifier s &&
  !["TypeError","assert","undefined","arguments","eval"].contains s

def header : Reader Binding
  | .word "var" :: .word name :: .gt :: .word "Object" :: .dot ::
      .word "getOwnPropertyDescriptor" :: .lp :: .word "RegExp" :: .dot ::
      .word "prototype" :: .comma :: .text k :: .rp :: .dot :: .word "get" ::
      .semi :: rest => do
    guard (fresh name ∧ Objects.Key.string k = Objects.RegExpConstructor.sourceKey)
    if let .word "var" :: .word sym :: .gt :: .word "Symbol" :: .lp :: .rp :: .semi ::
        tail := rest then
      guard (fresh sym ∧ sym ≠ name)
      return (⟨name,some sym⟩,tail)
    return (⟨name,none⟩,rest)
  | _ => none

def receiver (b : Binding) (inside : Bool) : Reader Receiver
  | .word "RegExp" :: .dot :: .word "prototype" :: ts => some (.prototype,ts)
  | .word "Symbol" :: .lp :: .rp :: ts => some (.symbol,ts)
  | .lc :: .rc :: ts => some (.other .plain,ts)
  | .lb :: .rb :: ts => some (.other .array,ts)
  | .lp :: .rp :: .word "=>" :: .lc :: .rc :: ts => some (.other .closure,ts)
  | .word "arguments" :: ts => if inside then some (.other .arguments,ts) else none
  | ts => do
    if let .word name :: rest := ts then
      if b.symbol == some name then return (.symbol,rest)
    let (d,tail) ← BoxedMethod.Parser.literal ts
    return (.primitive d,tail)

def call (b : Binding) (inside : Bool) : Reader Receiver
  | .word name :: .dot :: .word "call" :: .lp :: ts => do
    guard (name = b.name)
    let (x,.rp :: xs) ← receiver b inside ts | none
    return (x,xs)
  | _ => none

def assertion (b : Binding) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (x,.comma :: .text expected :: tail) ← call b false ts | none
    return (⟨x,.normal (.primitive (.text expected))⟩,← close none tail)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (x,tail) ← call b true ts
    return (⟨x,.typeError⟩,← close none (← blockEnd tail))
  | _ => none

def list (b : Binding) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | k+1,ts => do
    let (s,xs) ← assertion b ts
    return s :: (← list b k xs)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (b,tail) ← Parser.header (ts.map Lex.Token.kind)
  guard (!tail.isEmpty)
  Parser.list b tail.length tail
end JsProof.Test262.RegExpSource
