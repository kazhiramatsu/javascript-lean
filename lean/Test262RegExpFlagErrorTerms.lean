import Test262RegExpMatchErrorTerms
import Test262RegExpFlagErrorRun

/-! Fresh declarations, empty error constructors, guarded computed
methods and ordinary object literals. A literal result uses the
exact object captured by the getter. Error message operands are
limited to strings, with no evaluation effects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpFlagError.Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (blockEnd)
open RegExpMatchError.Parser (raiseBody)

def declaration : Reader String
  | .word "function" :: .word name :: .lp :: .rp :: .lc :: .rc :: xs => do
    guard (fresh ["arguments","eval"] name && Realm.freshError name)
    return (name,xs)
  | _ => none

def custom (ctor : String) : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word name :: .lp :: .rp :: xs => do
    guard (ctor = name)
    blockEnd xs
  | _ => none

def poison (field : String) : Tokens → Option Tokens
  | .comma :: .word "get" :: .word name :: xs => do
    guard (field = name)
    raiseBody xs
  | _ => none

def descriptor (field : String) : Tokens → Option Tokens
  | .comma :: .word name :: .colon :: .lc :: .word "get" :: xs => do
    guard (field = name)
    let .rc :: rest ← raiseBody xs | none
    return rest
  | _ => none

def hook (ctor name : String) : Reader Text
  | .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb ::
      .lp :: .word hint :: .rp :: .lc :: .word "if" :: .lp ::
      .word arg :: .equal true false :: .text s :: .rp :: .lc :: xs => do
    guard (fresh [ctor,name,"arguments","eval"] hint ∧ hint = arg)
    let tail ← custom ctor xs
    let after ← raiseBody (.lp :: .rp :: .lc :: tail)
    let ts ← poison "toString" after
    let .rc :: .semi :: rest ← poison "valueOf" ts | none
    return (s,rest)
  | _ => none

def definitions (name rx : String) : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "defineProperties" :: .lp :: .word obj :: .comma ::
      .lc :: .word "flags" :: .colon :: .lc :: .word "get" :: .lp :: .rp :: .lc ::
      .word "return" :: .word ref :: xs => do
    guard (rx = obj ∧ name = ref)
    let .rc :: tail ← blockEnd xs | none
    let ts ← descriptor "global" tail
    let .rc :: .rp :: .semi :: rest ← descriptor "unicode" ts | none
    return rest
  | _ => none

def setup (ctor : String) : Reader (String × Input)
  | .word "var" :: .word name :: .gt :: .lc :: xs => do
    guard (fresh [ctor,"arguments","eval"] name)
    match xs with
    | .word "get" :: .word "flags" :: .lp :: .rp :: .lc :: rest => do
      let tail ← custom ctor rest
      let ts ← poison "global" tail
      let .rc :: .semi :: endTokens ← poison "unicode" ts | none
      return ((name,.borrowed),endTokens)
    | _ => do
      let (s,.word "var" :: .word rx :: .gt :: .word pat :: .semi :: tail) ← hook ctor name xs
        | none
      guard (fresh [name,ctor,"arguments","eval"] rx)
      let last ← definitions name rx tail
      return ((rx,.literal s (← RegExpSyntax.literal pat)),last)
  | _ => none

end JsProof.Test262.RegExpFlagError.Parser
