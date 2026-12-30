import Test262IntlLocaleLikelyRows
import Test262IntlDateFractionSyntax

/-!
Separate whole-Script schedules for table records with default fields and
Object.entries loops. Numeric array keys, spreads, accessors and extra
statements cannot enter the grammar. Restrict templates to the exact pure
substitutions whose operands are bound here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLikely
open Values Objects


open Intl.Options (ascii)
open IntlDateFraction (extra take)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme



def msgCanon := "`new Intl.Locale(\"${tag}\").toString() returns \"${canonical}\"`"
def msgMax := "`new Intl.Locale(\"${tag}\").maximize().toString() returns \"${maximized}\"`"
def msgMin := "`new Intl.Locale(\"${tag}\").minimize().toString() returns \"${minimized}\"`"
def msgLarge := "`\"${maximal}\" should be maximal`"
def msgSmall := "`\"${minimal}\" should be minimal`"
def msgGrow := "`\"${input}\".maximize() should be \"${output}\"`"
def msgShrink := "`\"${input}\".minimize() should be \"${output}\"`"
def msgShort := "`\"${tag}\".minimize() should be \"${minimal}\"`"
def templates := [msgCanon,msgMax,msgMin,msgLarge,msgSmall,msgGrow,msgShrink,msgShort]
def next (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '`',_ => templates.findSome? fun s => extra s (c::cs)
  | '=', '>'::_ => if line then none else Runtime.Lex.read false line c cs
  | _,_ => Runtime.Lex.read false line c cs

def lex : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (p,tail) ← next line c cs
    let t ← lex fuel p.after tail
    return p.emit line t

def lexAll (s : String) : Result Tokens :=
  match lex (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported locale likely subtag token"

def string (s : String) := Lexeme.str (ascii s)

def create (v : Lexeme) : Words :=
  [.word "new",.word "Intl",.dot,.word "Locale",.lp,v,.rp]



def call (name : String) : Words := [.dot,.word name,.lp,.rp]

def assertSame (lhs : Words) (rhs msg : String) :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ lhs ++ call "toString" ++
    [.comma,.word rhs,.comma,.word msg,.rp,.semi]

def optional (key : String) : Option String → Words
  | none => []
  | some s => [.word key,.colon,string s,.comma]

def Conversion.body (r : Conversion) : Words :=
  [.lc,.word "tag",.colon,string r.input.text,.comma] ++ optional "canonical" r.name ++
    optional "maximized" r.largest ++ optional "minimized" r.shortest ++ [.rc,.comma]

def recordTable : Words :=
  [.word "var",.word "testData",.eq,.lb] ++ conversions.flatMap Conversion.body ++ [.rb,.semi]

def recordLoop : Words :=
  [.word "for",.lp,.word "const",.lc,.word "tag",.comma,
   .word "canonical",.eq,.word "tag",.comma,.word "maximized",.eq,.word "canonical",.comma,
   .word "minimized",.eq,.word "canonical",.rc,.word "of",.word "testData",.rp,.lc,
   .word "const",.word "loc",.eq] ++ create (.word "tag") ++ [.semi] ++
  assertSame (create (.word "tag")) "canonical" msgCanon ++
  assertSame (create (.word "tag") ++ call "maximize") "maximized" msgMax ++
  assertSame (create (.word "tag") ++ call "minimize") "minimized" msgMin ++ [.rc]

def dictionary (mode name : String) (ps : List Pair) : Words :=
  [.word mode,.word name,.eq,.lc] ++
    ps.flatMap (fun p => [string p.input.text,.colon,string p.expected.text,.comma]) ++ [.rc,.semi]

def large := "testDataMaximal"
def small := "testDataMinimal"
def suffixes : Words := [.word "const",.word "extras",.eq,.lb] ++
  extras.flatMap (fun s => [string s,.comma]) ++ [.rb,.semi]

def entries (up : Bool) : Words :=
  let name := if up then "maximal" else "minimal"
  let op := if up then "maximize" else "minimize"
  [.word "for",.lp,.word "const",.lb,.word "tag",.comma,.word name,.rb,
   .word "of",.word "Object",.dot,.word "entries",.lp,.word (if up then large else small),
   .rp,.rp,.lc] ++ assertSame (create (.word name) ++ call op) name (if up then msgLarge else msgSmall)

def eachExtra (up : Bool) : Words :=
  [.word "for",.lp,.word "const",.word "extra",.word "of",.word "extras",.rp,.lc,
   .word "const",.word "input",.eq,.word "tag",.plus,.word "extra",.semi,
   .word "const",.word "output",.eq,.word (if up then "maximal" else "minimal"),
   .plus,.word "extra",.semi] ++
  assertSame (create (.word "input") ++ call (if up then "maximize" else "minimize"))
    "output" (if up then msgGrow else msgShrink) ++ [.rc,.rc]

def failure (tag : Lexeme) : Words :=
  [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp,.arrow] ++
   create tag ++ [.rp,.semi]

def Program.body : Program → Words
  | .convert => recordTable ++ recordLoop
  | .likely => dictionary "const" large maximal ++ dictionary "const" small minimal ++ suffixes ++
     entries true ++ eachExtra true ++ entries false ++ eachExtra false ++ failure (.str privateOnly)
  | .remove => dictionary "var" small short ++ entries false ++
     assertSame (create (.word "tag") ++ call "minimize") "minimal" msgShort ++ [.rc]

def parse (ts : Tokens) : Option Program :=
  ([.convert,.likely,.remove] : List Program).find? fun p => (take p.body ts).any List.isEmpty
end JsProof.Test262.IntlLocaleLikely
