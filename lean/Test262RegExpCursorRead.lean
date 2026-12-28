import Test262RegExpCursorRun
import Test262RegExpWordInput
import Test262StringIterationRead

/-! Sticky/global state observations. The text operand is a literal.
A leading source literal is only legal within an assertion expression
in this grammar. Every identifier use must match its declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpCursor
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open Values (Text Datum)
open TypedArrayBrands (Reader Tokens)
open RegExpSyntax (Literal)
open RegExpWord.Parser (fresh)
open StringIteration.Parser (assertion)
open BigIntMethod.Parser (close blockEnd)
open BoxedMethod.Parser (literal)

def declaration (used : List String) : Reader (String × Literal)
  | .word "var" :: .word name :: .gt :: .word pattern :: .semi :: xs => do
    guard (fresh used name)
    return ((name,← RegExpSyntax.literal pattern),xs)
  | _ => none

def member : Reader (Method × Text)
  | .dot :: .word fn :: .lp :: .text s :: .rp :: xs => do
    return ((← method fn,s),xs)
  | _ => none

def invoke (base : String) : Reader (Method × Text)
  | .word name :: tail => do
    guard (name = base)
    member tail
  | _ => none

def setup (base : String) : Reader Setup
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word r ::
      .comma :: .text k :: .comma :: .lc :: .word "writable" :: .colon ::
      .word "false" :: .rc :: .rp :: .semi :: tail => do
    guard (r = base ∧ Objects.Key.string k = Objects.RegExpExec.lastKey)
    return (.lock,tail)
  | .word r :: .dot :: .word "lastIndex" :: .gt :: tail => do
    guard (r = base)
    let (value,.semi :: xs) ← literal tail | none
    return (.given value,xs)
  | ts => some (.clean,ts)

def answer (p : Literal) (op : Setup) (ts : Tokens) : Option Program := do
  let ((m,s),.comma :: tail) ← member ts | none
  let (d,tail) ← literal tail
  let [] ← close none tail | none
  return ⟨p,op,m,s,.value d⟩

def array (r pName : String) (p : Literal) (ts : Tokens) : Option Program := do
  guard (fresh [r] pName)
  let (op,.word id :: .gt :: xs) ← setup r ts | none
  guard (id = pName)
  let ((m,s),.semi :: .word "assert" :: .lp :: .word name :: .word "!==" ::
      .word "null" :: .rp :: .semi :: xs) ← invoke r xs | none
  guard (name = pName)
  let (len,xs) ← literal (← assertion pName "length" xs)
  let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word a ::
      .lb :: .decimal 0 :: .rb :: .comma :: xs ← close none xs | none
  guard (a = pName)
  let (v,tail) ← literal xs
  let [] ← close none tail | none
  return ⟨p,op,m,s,.array len v⟩

def request (r : String) (p : Literal) (op : Setup) : Tokens → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" ::
      .comma :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((m,s),tail) ← invoke r xs
    let [.rp,.semi] ← blockEnd tail | none
    return ⟨p,op,m,s,.typeError⟩
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: xs => do
    guard (r = name)
    answer p op xs
  | ts => do
    let ((m,s),.semi :: xs) ← invoke r ts | none
    let (d,tail) ← literal (← assertion r "lastIndex" xs)
    let [] ← close none tail | none
    return ⟨p,op,m,s,.offset d⟩

def read : Tokens → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word pattern :: tail => do
    answer (← RegExpSyntax.literal pattern) .clean tail
  | ts => do
    let ((r,p),tail) ← declaration [] ts
    match tail with
    | .word "var" :: .word name :: .semi :: xs => array r name p xs
    | _ =>
      let (op,xs) ← setup r tail
      request r p op xs

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpCursor
