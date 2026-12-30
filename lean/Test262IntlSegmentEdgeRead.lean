import Test262IntlSegmentFieldsRead

/-!
Complete endpoint loops in two variants. Keep abstract equality distinct from strict equality. The two compared values are always strings. A required line boundary after the last message append supplies ASI.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentEdge
open Values Objects


open IntlDateFraction (extra take immediate)
open IntlSegmentFields (template q Words samples same)
open Runtime.Lex (Part)
abbrev Tokens := Runtime.Tokens

def lead := "granularity: ${granularity} input: ${input}"
def extend := " containing(${input.length - 1}) "
def caption (s : String) := "${msg} " ++ s
def titles := [lead,extend] ++ ["containing(0) index","containing(0) input","containing(0) segment",
  "index > 0","index","input","segment"].map caption

def read (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  match c,cs with
  | '`',_ => titles.findSome? (fun k => extra (template k) (c::cs))
  | '=','='::'='::_ => none
  | '=','='::rest => some (.symbol (.word "=="),rest)
  | _,_ => IntlSegmentFields.read line c cs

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
  | none => reject "syntax" "unsupported endpoint token"

structure Program where
  breakable : Bool
  inputs : List Text
  deriving Lean.ToExpr,Repr

def head (many : Bool) : Words :=
  [.word "const",.word "granularities",.eq,.lb,.word "undefined",.comma,q "grapheme",.comma,q "word"] ++
  (if many then [] else [.comma,q "sentence"]) ++
  [.rb,.semi,.word "const",.word "inputs",.eq,.lb]

def setup : Words := [.semi] ++ IntlSegmentFields.visit "granularities" "granularity" ++
  [.word "const",.word "segmenter",.eq,.word "new",.word "Intl",.dot,.word "Segmenter",.lp,
   .word "undefined",.comma,.lc,.word "granularity",.rc,.rp,.semi] ++
  IntlSegmentFields.visit "inputs" "input" ++
  [.word "const",.word "segment",.eq,.word "segmenter",.dot,.word "segment",.lp,.word "input",.rp,.semi]

def request (name : String) (arg : Words) : Words :=
  [.word "const",.word name,.eq,.word "segment",.dot,.word "containing",.lp] ++ arg ++ [.rp,.semi]

def endLoops : Words := [.rc,.rp,.semi,.rc,.rp,.semi]

def units (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "let",.word "index",.eq,.number 0,.semi,.word "index",
    .word "<",.word "input",.dot,.word "length",.semi,.word "index"] ts
  let t ← immediate [.increment,.rp,.lc] t
  take (request "result" [.word "index"] ++ same [.number 0,.comma,.word "result",.dot,.word "index"] ++
    same [.word "input",.comma,.word "result",.dot,.word "input"] ++
    same [.word "input",.comma,.word "result",.dot,.word "segment"] ++ [.rc]) t

def condition (xs : Words) (s : String) :=
  same (xs ++ [.comma,.word (template (caption s))])
def subset (name msg : String) :=
  condition [.word "false",.comma,.word name,.dot,.word "segment",.word "==",.word "input"] msg

def beginning : Words :=
  [.word "let",.word "msg",.eq,.word (template lead),.semi] ++
  request "first" [.number 0] ++
  condition [.number 0,.comma,.word "first",.dot,.word "index"] "containing(0) index" ++
  condition [.word "input",.comma,.word "first",.dot,.word "input"] "containing(0) input" ++
  subset "first" "containing(0) segment"

def ending : Words :=
  condition [.word "true",.comma,.word "last",.dot,.word "index",.word ">",.number 0] "index > 0" ++
  condition [.word "true",.comma,.word "last",.dot,.word "index",.word "<",.word "input",
    .dot,.word "length"] "index" ++
  condition [.word "input",.comma,.word "last",.dot,.word "input"] "input" ++ subset "last" "segment"

def endpoints (ts : Tokens) : Option Tokens := do
  let t ← take beginning ts
  let t ← take (request "last" [.word "input",.dot,.word "length",.minus,.number 1] ++
    [.word "msg",.addEq,.word (template extend)]) t
  let ⟨_,true⟩::_ ← some t | none
  take ending t

def program (many : Bool) (ts : Tokens) : Option Program := do
  let (ss,t) ← samples 32 (← take (head many) ts)
  let t ← take setup t
  let t ← if many then endpoints t else units t
  let [] ← take endLoops t | none
  return ⟨many,ss⟩

def parse (ts : Tokens) := program true ts <|> program false ts

end JsProof.Test262.IntlSegmentEdge
