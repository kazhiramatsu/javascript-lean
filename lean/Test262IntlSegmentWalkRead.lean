import Test262IntlDateFractionSyntax
import ObjectIntlOptions

/-!
Read the full loop nests and repeated assertions. Reject a line break before the postfix increment. Only declaration initializers and final literal expectations vary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentWalk
open Values Objects


open IntlDateFraction (scan take immediate Reader)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Segments token"

inductive Program where
  | shared (s expect : Text)
  | separate (s t expect : Text)
  | mixed (s expect : Text)
  deriving Repr,Lean.ToExpr

def init : Words := [.word "const",.word "segmenter",.eq,.word "new",.word "Intl",.dot,
  .word "Segmenter",.lp,.rp,.semi]

def input (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str s,_⟩::⟨.semi,_⟩::rest ← take [.word "const",.word name,.eq] ts | none
  return (s,rest)

def segment (tag : String) : Words := [.word "const",.word ("segments" ++ tag),.eq,
  .word "segmenter",.dot,.word "segment",.lp,.word ("input" ++ tag),.rp,.semi]

def result (name : String) : Words := [.word "let",.word name,.eq,.str [],.semi]

def each (v tag : String) : Words := [.word "for",.lp,.word "let",.word v,.word "of",
  .word ("segments" ++ tag),.rp,.lc]

def emit (name v : String) : Words :=
  [.word name,.addEq,.word v,.dot,.word "segment",.semi]
def divider (name : String) : Words := [.word name,.addEq,.str [58],.semi,.rc]

def nestedTokens (a b u v : String) := each a u ++ each b v ++
  emit "result" a ++ emit "result" b ++ [.rc] ++ divider "result"

def same : Words := [.word "assert",.dot,.word "sameValue",.lp]
def finish (name : String) (ts : Tokens) : Option Text := do
  let ⟨.str s,_⟩::t ← take same ts | none
  let [] ← take [.comma,.word name,.rp,.semi] t | none
  return s

def separate (ts : Tokens) : Option Program := do
  let (s,a) ← input "input1" ts
  let (t,b) ← input "input2" a
  let c ← take (segment "1" ++ segment "2" ++ result "result") b
  let c ← take (nestedTokens "v1" "v2" "1" "2") c
  let c ← take (nestedTokens "v2" "v1" "2" "1") c
  return .separate s t (← finish "result" c)

def lookup : Words := [.word "containing_result",.eq,.word "segments",.dot,
  .word "containing",.lp,.word "i",.rp,.semi]
def message (timing : String) : Words := [.word "msg",.eq,.str (ascii "containing("),.plus,
  .word "i",.plus,.str (ascii (") " ++ timing ++ " the loop. ")),.semi]
def checkField (k : String) (want : Words) : Words :=
  same ++ want ++ [.comma,.word "containing_result",.dot,.word k,.comma,.word "msg",
                   .plus,.str (ascii k),.rp,.semi]
def fields := checkField "segment" [.word "input",.lb,.word "i",.rb] ++
  checkField "index" [.word "i"] ++ checkField "input" [.word "input"]

def mixed (s : Text) (ts : Tokens) : Option Program := do
  let t ← take (result "next_result" ++ [.word "for",.lp,.word "let",.word "i",.eq,.number 0,
    .semi,.word "i",.word "<",.word "input",.dot,.word "length",.semi,.word "i"]) ts
  let t ← immediate [.increment,.rp,.lc,.word "let"] t
  let t ← take (lookup ++ [.word "let"] ++ message "before" ++ fields) t
  let t ← take (each "v" "" ++ emit "next_result" "v" ++
    [.word "next_result",.addEq,.str [58],.semi]) t
  let t ← take (message "inside" ++ lookup ++ fields ++ [.rc,.rc]) t
  return .mixed s (← finish "next_result" t)

def single (ts : Tokens) : Option Program := do
  let (s,t) ← input "input" ts
  let t ← take (segment "") t
  match take (result "result" ++ nestedTokens "v1" "v2" "" "") t with
  | some a => return .shared s (← finish "result" a)
  | none => mixed s t

def parse (ts : Tokens) : Option Program := do
  let t ← take init ts
  separate t <|> single t

end JsProof.Test262.IntlSegmentWalk
