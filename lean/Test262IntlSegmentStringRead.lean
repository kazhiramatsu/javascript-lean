import Test262IntlDateFractionSyntax
import ObjectIntlOptions

/-!
Full destructuring, argument spread, result spread, property observation and side-effect-free diagnostic template. The final Symbol call must be inside the arrow passed to assert.throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentString
open Values Objects


open Runtime.Lex (Part)
open IntlDateFraction (extra take arrow Reader)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme

inductive Argument where
  | omitted | undef | null | flag (b : Bool)
  | twelve | decimal | array | plain
  deriving Lean.ToExpr,Repr

structure Row where
  arg : Argument
  expected : Text
  deriving Lean.ToExpr,Repr

abbrev Program := List Row

def template := "`Expected segment \"${expected}\", found \"${actual}\" for arguments ${args}`"

def read (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  match c,cs with
  | '`',_ => extra template (c::cs)
  | '.','.'::'.'::tail => some (.symbol (.word "..."),tail)
  | '1',_ => extra "1.23" (c::cs) <|> Runtime.Lex.read false line c cs
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (part,tail) ← read line c cs
    let rest ← scan fuel part.after tail
    return part.emit line rest

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported segment spread token"

def q (s : String) := Runtime.Lexeme.str (ascii s)

def argument : Reader Argument
  | ⟨.rb,_⟩::ts => some (.omitted,ts)
  | ⟨.word "undefined",_⟩::⟨.rb,_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_⟩::⟨.rb,_⟩::ts => some (.null,ts)
  | ⟨.word "true",_⟩::⟨.rb,_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::⟨.rb,_⟩::ts => some (.flag false,ts)
  | ⟨.number 12,_⟩::⟨.rb,_⟩::ts => some (.twelve,ts)
  | ⟨.word "1.23",_⟩::⟨.rb,_⟩::ts => some (.decimal,ts)
  | ⟨.lc,_⟩::⟨.rc,_⟩::⟨.rb,_⟩::ts => some (.plain,ts)
  | ts => do return (.array,← take [.lb,q "a",.comma,q "b",.rb,.rb] ts)

def table : Nat → Reader Program
  | _,⟨.rb,_⟩::t => some ([],t)
  | n+1,⟨.lb,_⟩::⟨.lb,_⟩::t => do
    let (arg,t) ← argument t
    let ⟨.comma,_⟩::⟨.str s,_⟩::⟨.rb,_⟩::⟨.comma,_⟩::t := t | none
    let (rest,t) ← table n t
    return (⟨arg,s⟩::rest,t)
  | _,_ => none

def setup : Words := [.semi,.word "const",.word "segmenter",.eq,.word "new",.word "Intl",.dot,
  .word "Segmenter",.lp,q "en",.comma,.lc,q "granularity",.colon,q "word",.rc,.rp,.semi,
  .word "for",.lp,.word "const",.lb,.word "args",.comma,.word "expected",.rb,.word "of",
  .word "tests",.rp,.lc]

def loop : Words := [.word "const",.word "segments",.eq,.word "segmenter",.dot,.word "segment",
  .lp,.word "...",.word "args",.rp,.semi,.word "const",.word "actual",.eq,.lb,.word "...",
  .word "segments",.rb,.lb,.number 0,.rb,.dot,.word "segment",.semi,
  .word "assert",.dot,.word "sameValue",.lp,.word "actual",.comma,.word "expected",.comma,
  .word template,.rp,.semi,.rc]

def bad : Words := [.word "const",.word "symbol",.eq,.word "Symbol",.lp,.rp,.semi,
  .word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp]

def parse (ts : Tokens) : Option Program := do
  let (rows,ts) ← table 32 (← take [.word "const",.word "tests",.eq,.lb] ts)
  let t ← take (setup ++ loop ++ bad) ts
  let [] ← take [.word "segmenter",.dot,.word "segment",.lp,.word "symbol",.rp,.rp,.semi]
    (← arrow t) | none
  return rows

end JsProof.Test262.IntlSegmentString
