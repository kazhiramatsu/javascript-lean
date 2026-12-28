import Test262RegExpMatchOrderRun
import Test262PrefixCountScan
import Test262RegExpWordInput

/-! The three bindings must be distinct and cannot shadow standard
names or the arguments object inside any getter or method. Calls.push
only accepts a literal string and no unparsed argument expressions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14500
namespace JsProof.Test262.RegExpMatchOrder.Parser
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (blockEnd)
open BoxedMethod.Parser (literal)

structure Names where
  count : String
  log : String
  receiver : String

def descriptor (count : String) : Reader Bool
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "RegExp" ::
      .dot :: .word "prototype" :: .comma :: .word "Symbol" :: .dot :: .word "match" ::
      .comma :: .lc :: .word "get" :: .colon :: .word "function" :: .lp :: .rp ::
      .lc :: .word "++" :: .word id :: .semi :: .word "return" :: xs => do
    guard (id = count)
    let (.flag b,xs) ← literal xs | none
    let .rc :: .rp :: .semi :: tail ← blockEnd xs | none
    return (b,tail)
  | _ => none

def globals : Reader (Names × Bool)
  | .word "var" :: .word count :: .gt :: .decimal 0 :: .semi :: xs => do
    guard (fresh ["arguments","eval"] count)
    let (b,.word "var" :: .word log :: .gt :: .lb :: .rb :: .semi ::
        .word "var" :: .word obj :: .gt :: .lc :: xs) ← descriptor count xs | none
    guard (fresh ["arguments","eval",count] log ∧ fresh ["arguments","eval",count,log] obj)
    return ((⟨count,log,obj⟩,b),xs)
  | _ => none

def push (n : Names) : Reader Text
  | .word log :: .dot :: .word "push" :: .lp :: .text text :: .rp :: tail => do
    guard (log = n.log)
    return (text,tail)
  | _ => none

def matchingBody (n : Names) : Reader (Text × Bool)
  | .word "get" :: .lb :: .word "Symbol" :: .dot :: .word "match" :: .rb ::
      .lp :: .rp :: .lc :: tail => do
    let (label,.semi :: .word "return" :: xs) ← push n tail | none
    let (.flag b,xs) ← literal xs | none
    let .comma :: xs ← blockEnd xs | none
    return ((label,b),xs)
  | _ => none

def toStringBody (n : Names) : Reader Text
  | .lc :: .word "toString" :: .lp :: .rp :: .lc :: xs => push n xs
  | _ => none

def flagsBody (n : Names) : Reader (Text × Text × Text)
  | .word "get" :: .word "flags" :: .lp :: .rp :: .lc :: tail => do
    let (label,.semi :: .word "return" :: xs) ← push n tail | none
    let (convert,.semi :: .word "return" :: .text flags :: xs) ← toStringBody n xs | none
    let .rc :: xs ← blockEnd xs | none
    let xs ← blockEnd xs
    let .rc :: .semi :: xs := (match xs with | .comma :: t => t | t => t) | none
    return ((label,convert,flags),xs)
  | _ => none

def loan (n : Names) : Reader Text
  | .word "RegExp" :: .dot :: .word "prototype" :: .lb :: .word "Symbol" ::
      .dot :: .word "matchAll" :: .rb :: .dot :: .word "call" ::
      .lp :: .word name :: .comma :: tail => do
    guard (name = n.receiver)
    let (arg,xs) ← toStringBody n tail
    let .rc :: .rp :: .semi :: xs ← blockEnd xs | none
    return (arg,xs)
  | _ => none

end JsProof.Test262.RegExpMatchOrder.Parser
