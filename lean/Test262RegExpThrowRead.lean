import Test262RegExpThrowRun

/-! A complete throwing expression inside a failure message. The
conversion object has distinct toString, valueOf or @@toPrimitive
fields. A method has no arguments or free variables. The assertion
must inspect the catch binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpThrow
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open Objects (Key)
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open RegExpWord.Parser (fresh)
open StringCast (Entry Fields)
open RegExpCursor.Parser (declaration invoke)
open RegExpSyntax (Literal)

def field : Reader Entry
  | .colon :: .word "void" :: .decimal 0 :: tail => some (.datum .undef,tail)
  | xs => StringCast.Parser.entry {} xs

def fields (seen : List Key) : Nat → Reader Fields
  | _,.rc :: xs => some ([],xs)
  | k+1,ts => do
    let (name,tail) ← StringCast.Parser.key ts
    guard (!seen.contains name)
    let (item,tail) ← field tail
    match tail with
    | .rc :: xs => return ([(name,item)],xs)
    | .comma :: xs =>
      let (rest,last) ← fields (name :: seen) k xs
      return ((name,item) :: rest,last)
    | _ => none
  | _,_ => none

def attempt : Tokens → Option Tokens
  | .word "try" :: .lc :: .word "throw" :: .word "new" ::
      .word "Test262Error" :: .lp :: .text _ :: .sign false :: .lp :: xs => some xs
  | _ => none

def handler (used : List String) : Tokens → Option Text
  | .rp :: .rp :: .semi :: .rc ::
      .word "catch" :: .lp :: .word name :: .rp :: .lc ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word ref :: .comma :: .text s :: tail => do
    guard (fresh used name ∧ ref = name)
    let [.rc] ← close none tail | none
    return s
  | _ => none

def direct (ts : Tokens) : Option Program := do
  let .word pattern :: .dot :: .word op :: .lp :: .lc :: xs ← attempt ts | none
  let (fs,.rp :: tail) ← fields [] 3 xs | none
  return ⟨← RegExpSyntax.literal pattern,← RegExpCursor.method op,fs,.input,← handler [] tail⟩

def assign (r : String) (p : Literal) (used : List String) (earlier : Option RegExpArray.Row) :
    Tokens → Option Program
  | .word "var" :: .word obj :: .gt :: .lc :: xs => do
    guard (fresh used obj)
    let (fs,.semi :: tail) ← fields [] 3 xs | none
    let .word id :: .semi :: tail ← RegExpOperand.Parser.assign r tail | none
    guard (id = obj)
    let ((m,s),tail) ← invoke r (← attempt tail)
    return ⟨p,m,fs,.position earlier s,← handler (obj :: used) tail⟩
  | _ => none

def earlier (r : String) (p : Literal) : Tokens → Option Program
  | .word "var" :: .word out :: .gt :: xs => do
    guard (fresh [r] out)
    let ((.exec,input),.semi :: .word "var" :: .word want :: tail) ← invoke r xs | none
    guard (fresh [r,out] want)
    let n := RegExpArray.Parser.Names.mk (some r) out want none
    let (x,tail) ← RegExpArray.Parser.checks n tail
    let arg := RegExpOperand.Operand.value (.plain (.simple (.atom (.datum (.text input)))))
    assign r p n.used (some ⟨none,arg,x⟩) tail
  | _ => none

def offset (ts : Tokens) : Option Program := do
  let ((r,p),tail) ← declaration [] ts
  assign r p [r] none tail <|> earlier r p tail

end Parser
def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let kinds := ts.map Lex.Token.kind
  Parser.direct kinds <|> Parser.offset kinds

end JsProof.Test262.RegExpThrow
