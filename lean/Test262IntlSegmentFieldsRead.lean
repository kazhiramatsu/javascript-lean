import Test262IntlSegmentFieldsLex
import ObjectIntlSegmentWalk
import ObjectIntlOptions

/-!
Parse the bare constructor line, the literal array with trailing comma, every membership and own-property test, the push and the final join. The other two productions cover all code-unit lookups and their complete diagnostics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentFields
open Values Objects


open Intl.SegmentWalk (Granularity)
open IntlDateFraction (take immediate Reader)
open Intl.Options (ascii)
abbrev Words := List Runtime.Lexeme

inductive Mode where
  | iteration (g : Granularity)
  | queries (words : Bool)
  deriving Repr,Lean.ToExpr

structure Program where
  mode : Mode
  inputs : List Text
  deriving Repr,Lean.ToExpr

def q (s : String) := Runtime.Lexeme.str (ascii s)
def same (xs : Words) : Words := [.word "assert",.dot,.word "sameValue",.lp] ++ xs ++ [.rp,.semi]
def field (k : String) : Words := [.word "v",.dot,.word k]
def typeOf (k typ : String) := same ([q typ,.comma,.word "typeof"] ++ field k)
def positive (k : String) := same ([.word "true",.comma] ++ field k ++
  if k = "index" then [.word ">=",.number 0,.comma,q "index >= 0"]
  else [.dot,.word "length",.word ">",.number 0,.comma,q "length > 0"])

def compare (v : String) (word : Bool) : Words :=
  [.word "assert",.dot,.word "compareArray",.lp,.word "Object",.dot,
   .word "getOwnPropertyNames",.lp,.word v,.rp,.comma,.lb,q "segment",.comma,q "index",
   .comma,q "input"] ++ (if word then [.comma,q "isWordLike"] else []) ++ [.rb,.rp,.semi]

def samples : Nat → Reader (List Text)
  | _,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,⟨.str s,_⟩::⟨.comma,_⟩::ts => do
    let (ss,t) ← samples n ts
    return (s::ss,t)
  | _,_ => none

def iterableHead : Words :=
  [.word "const",.word "seg",.eq,.word "new",.word "Intl",.dot,.word "Segmenter",.lp,
   .lb,.rb,.comma,.lc,.word "granularity",.colon]

def readGranularity : Reader Granularity
  | ⟨.str s,_⟩::t =>
    if s = ascii "grapheme" then some (.grapheme,t)
    else if s = ascii "word" then some (.word,t)
    else if s = ascii "sentence" then some (.sentence,t)
    else none
  | _ => none

def enters : Words := [.rp,.lc,.word "let",.word "segments",.eq,.lb,.rb,.semi,
  .word "for",.lp,.word "const",.word "v",.word "of",.word "seg",.dot,
  .word "segment",.lp,.word "text",.rp,.rp,.lc]

def bounds := typeOf "segment" "string" ++ positive "segment" ++
  typeOf "index" "number" ++ positive "index" ++
  same ([.word "true",.comma] ++ field "index" ++ [.word "<",.word "text",.dot,
    .word "length",.comma,q "index < input.length"]) ++
  typeOf "input" "string" ++ same ([.word "text",.comma] ++ field "input")

def flag (word : Bool) :=
  (if word then typeOf "isWordLike" "boolean"
   else same ([.word "undefined",.comma] ++ field "isWordLike")) ++
  same [.word (if word then "true" else "false"),.comma,.word "v",.dot,.word "hasOwnProperty",
    .lp,q "isWordLike",.rp]

def copy := same ([.word "text",.dot,.word "slice",.lp] ++ field "index" ++ [.comma] ++
  field "index" ++ [.plus] ++ field "segment" ++
  [.dot,.word "length",.rp,.comma] ++ field "segment")

def conclusion : Words :=
  [.word "segments",.dot,.word "push",.lp,.word "v",.dot,.word "segment",.rp,.semi,.rc] ++
  same [.word "text",.comma,.word "segments",.dot,.word "join",.lp,.str [],.rp] ++ [.rc]

def iterable (ts : Tokens) : Option Program := do
  let (g,t) ← readGranularity (← take iterableHead ts)
  let ⟨.word "for",true⟩::t ← take [.rc,.rp] t | none
  let (ss,t) ← samples 32 (← take [.lp,.word "const",.word "text",.word "of",.lb] t)
  let t ← take (enters ++ bounds) t
  let word := decide (g = .word)
  let t ← take (flag word ++ copy ++ compare "v" word) t
  let [] ← take conclusion t | none
  return ⟨.iteration g,ss⟩

def others : Words := [.word "const",.word "other_granularities",.eq,.lb,.word "undefined",
  .comma,q "grapheme",.comma,q "sentence",.rb,.semi]

def visit (s arg : String) : Words := [.word s,.dot,.word "forEach",.lp,.word "function",
  .lp,.word arg,.rp,.lc]

def outer (word : Bool) : Words :=
  [.semi] ++ (if word then [.word "const",.word "granularity",.eq,q "word",.semi]
    else visit "other_granularities" "granularity") ++
  [.word "const",.word "segmenter",.eq,.word "new",.word "Intl",.dot,.word "Segmenter",
   .lp,.word "undefined",.comma,.lc,.word "granularity",.rc,.rp,.semi] ++
  visit "inputs" "input" ++
  [.word "const",.word "segment",.eq,.word "segmenter",.dot,.word "segment",.lp,
   .word "input",.rp,.semi,.word "for",.lp,.word "let",.word "index",.eq,.number 0,.semi,
   .word "index",.word "<",.word "input",.dot,.word "length",.semi,.word "index"]

def lookup : Words :=
  [.increment,.rp,.lc,.word "const",.word "result",.eq,.word "segment",.dot,
   .word "containing",.lp,.word "index",.rp,.semi,.word "const",.word "msg",.eq]

def title (word : Bool) : Words :=
  if word then [q "granularity: ",.plus,.word "granularity",.plus,q " input: ",.plus,
    .word "input",.plus,q " containing(",.plus,.word "index",.plus,q ") ",.semi]
  else [.word (template lead),.semi]

def message (word : Bool) (k : String) : Words :=
  if word then [.word "msg",.plus,q k]
  else [.word (template (tailTitle (" " ++ k)))]

def lookupFields (word : Bool) :=
  same ([.word "true",.comma,.word "result",.dot,.word "index",.word ">=",.number 0,.comma] ++
    message word "index >= 0") ++
  same ([.word "true",.comma,.word "result",.dot,.word "index",.word "<",.word "input",.dot,
    .word "length",.comma] ++ (if word then message true "index < " ++
      [.plus,.word "input",.dot,.word "length"] else message false "index")) ++
  same ([q "string",.comma,.word "typeof",.word "result",.dot,.word "input",.comma] ++
    message word "input") ++
  (if word then same ([q "boolean",.comma,.word "typeof",.word "result",.dot,
    .word "isWordLike",.comma] ++ message true "isWordLike should be boolean")
   else same ([.word "undefined",.comma,.word "result",.dot,.word "isWordLike",.comma] ++
    message false "isWordLike should be undefined"))

def queries (word : Bool) (ts : Tokens) : Option Program := do
  let t ← if word then some ts else take others ts
  let (ss,t) ← samples 32 (← take [.word "const",.word "inputs",.eq,.lb] t)
  let t ← immediate lookup (← take (outer word) t)
  let t ← take (title word ++ lookupFields word) t
  let t ← take (compare "result" word ++ [.rc,.rc,.rp,.semi]) t
  let [] ← if word then some t else take [.rc,.rp,.semi] t | none
  return ⟨.queries word,ss⟩

def parse (ts : Tokens) := iterable ts <|> queries false ts <|> queries true ts

end JsProof.Test262.IntlSegmentFields
