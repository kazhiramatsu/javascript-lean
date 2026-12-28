import Test262RegExpZeroRun

/-! The callback returns either a data property holding a throwing
conversion object or a getter closing over the saved match. Local,
outer and receiver names must denote distinct bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpZero.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpClosures.Parser (safe raises disable)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (blockEnd close)

structure Names where
  rx : String
  slot : String
  copy : String
  op : Effect

def Names.valid (n : Names) (used : List String) :=
  fresh used n.rx && safe n.rx && fresh (n.rx :: used) n.slot && safe n.slot &&
    fresh (n.slot :: n.rx :: used) n.copy && safe n.copy

def conversion (key : String) : Tokens → Option Tokens
  | .lc :: .word name :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (key = name)
    let .rc :: tail ← raises xs | none
    return tail
  | _ => none

def mutate : Reader (String × Effect)
  | .word name :: .dot :: .word "lastIndex" :: .gt :: xs => do
    let .semi :: tail ← conversion "valueOf" xs | none
    return ((name,.poison),tail)
  | ts => do
    let (.disable name,tail) ← disable {} ts | none
    return ((name,.disable),tail)

def returned (copy : String) : Reader (String × Effect)
  | .word "return" :: .lc :: .word "get" :: .decimal 0 :: .lp :: .rp :: .lc :: xs => do
    let (edit,.word "return" :: .word name :: tail) ← mutate xs | none
    guard (copy = name)
    let .rc :: tail ← blockEnd tail | none
    return (edit,← blockEnd tail)
  | _ => none

def once : Reader Names
  | .word "var" :: .word copy :: .gt :: .word slot :: .semi ::
      .word "if" :: .lp :: .word test :: .equal true false :: .word "null" :: .rp :: .lc ::
      .word "return" :: .word "null" :: xs => do
    let .word update :: .gt :: .word "null" :: .semi :: tail ← blockEnd xs | none
    guard (copy = test ∧ slot = update)
    let ((rx,e),tail) ← returned copy tail
    return (⟨rx,slot,copy,e⟩,tail)
  | _ => none

def direct : Tokens → Option Tokens
  | .word "return" :: .lc :: .decimal 0 :: .colon :: xs => do
    let .rc :: tail ← conversion "toString" xs | none
    blockEnd tail
  | _ => none

def call (rx : String) : Reader Values.Text
  | .word obj :: xs => do
    guard (obj = rx)
    let .lp :: .text s :: .rp :: tail ← RegExpProtocol.Parser.computed .matches xs | none
    return (s,tail)
  | _ => none

def observe (rx : String) (source : RegExpSyntax.Literal) (separate : Bool)
    (plan : Plan) : Tokens → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word kind :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (s,tail) ← call rx xs
    let [] ← close none (← blockEnd tail) | none
    return ⟨source,separate,plan,s,.failure (← RegExpProtocol.Parser.error kind)⟩
  | ts => do
    let (s,[.semi]) ← call rx ts | none
    return ⟨source,separate,plan,s,.ignore⟩

end JsProof.Test262.RegExpZero.Parser
