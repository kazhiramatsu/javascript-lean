import Test262BufferWindowRun
import Test262BufferCopyRead
import Test262BufferBrandTerms

/-!
Complete source templates preserve array indices, observation order, return-line restrictions, hook bodies and assertion messages.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferWindow
open JsProof.Test262.Runtime (Lexeme Tokens)
abbrev lex := BufferBrand.lex

namespace Read
open BufferBrand.Read (Parts txt head reset hook declared throws)
open BufferCopy.Read (v buffer loop atIndex view numberList)

def invoke (obj : String) (args : Parts) (method := "sliceToImmutable") : Parts :=
  [.word obj,.dot,.word method,.lp] ++ args ++ [.rp]

def compare (left right : Parts) (msg : Option String := none) : Parts :=
  [.word "assert",.dot,.word "compareArray",.lp] ++ left ++ [.comma] ++ right ++
  (match msg with | some s => [.comma,txt s] | none => []) ++ [.rp,.semi]

def trace (values : Parts) (msg : Option String := none) : Parts :=
  compare [.word "calls"] ([.lb] ++ values ++ [.rb]) msg

def detach (name : String) : Parts :=
  [.word "$DETACHBUFFER",.lp,.word name,.rp,.semi]

def basic (n : Nat) := buffer [.number n]

def species (n a z : Nat) : Parts :=
  [.word "var"] ++ reset ++ v "speciesConstructor" [.lc,.rc] ++
  [.word "speciesConstructor",.lb,.word "Symbol",.dot,.word "species",.rb,
    .eq,.word "function",.lp,.word "length",.rp,.lc,
    .word "calls",.dot,.word "push",.lp,txt "Symbol.species(",.plus,.word "length",
    .plus,txt ")",.rp,.semi,.word "return"] ++ invoke "arrayBuffer" [] ++ [.semi,.rc,.semi] ++
  v "arrayBuffer" (basic n) ++
  [.word "arrayBuffer",.dot,.word "constructor",.eq,.word "speciesConstructor",.semi] ++
  throws (invoke "arrayBuffer" [] "slice") [] ++ trace [txt "Symbol.species(8)"] ++
  reset ++ throws (declared "start" a ++ declared "end" z ++
    invoke "arrayBuffer" [.word "start",.comma,.word "end"] "slice") [] ++
  trace [txt "start.valueOf",.comma,txt "end.valueOf",.comma,txt "Symbol.species(1)"]
    (some "Must read arguments before SpeciesConstructor.")

def callback (body : Parts) : Parts :=
  [.lc,.word "valueOf",.lp,.rp,.lc] ++ body ++ [.rc,.rc]

def detached (n a z : Nat) : Parts :=
  [.word "var"] ++ reset ++ declared "start" a ++ declared "end" z ++
  v "detached" (basic n) ++ detach "detached" ++
  throws (invoke "detached" [.word "start",.comma,.word "end"]) [] ++
  trace [] (some "Must verify non-detachment before reading arguments.")

def detaching (n a z : Nat) : Parts :=
  head .slice ++ v "ab" (basic n) ++ [.word "var"] ++ reset ++
  v "objStart" (hook "start" a) ++
  v "objEnd" (callback (detach "ab" ++
    [.word "calls",.dot,.word "push",.lp,txt "end.valueOf",.rp,.semi,
    .word "return",.number z,.semi])) ++
  throws (invoke "ab" [.word "objStart",.comma,.word "objEnd"]) [] ++
  trace [txt "start.valueOf",.comma,txt "end.valueOf"]

def painted (n cap : Nat) : Parts :=
  v "source" (buffer [.number n] [.number cap]) ++ view "view" "source" ++
  loop "i" [.number 0] [.number n] ++ atIndex "view" "i" ++
  [.eq,.word "i",.plus,.number 1,.semi]

def resized (size : Lexeme) : Parts :=
  [.word "source",.dot,.word "resize",.lp,size,.rp,.semi]

def array (contents : List Nat) : Parts := [.lb] ++ numberList contents ++ [.rb]

def newView : Parts :=
  [.word "new",.word "Uint8Array",.lp,.word "dest",.rp]

def readAgain (msg : String) : Parts :=
  compare [.word "destView"] [.word "expectContents"] (some msg) ++
  compare newView [.word "expectContents"] (some ("new view " ++ msg))

def modify (n cap : Nat) (contents : List Nat) (value shrink : Nat) : Parts :=
  painted n cap ++ v "dest" (invoke "source" []) ++ v "expectContents" (array contents) ++
  view "destView" "dest" ++ compare [.word "destView"] [.word "expectContents"] ++
  [.word "view",.lb,.number 0,.rb,.eq,.number value,.semi] ++
  readAgain "after source overwrite" ++
  [.word "if",.lp,.word "source",.dot,.word "resize",.rp,.lc] ++
  resized (.number shrink) ++ readAgain "after resize" ++ [.rc] ++
  detach "source" ++ readAgain "after detach"

def shifts (size : Lexeme) (neg : Nat) :=
  callback (resized size ++ [.word "return",.minus,.number neg,.semi])

def namedArgs : Parts := [.word "start",.comma,.word "end"]

def again (n : Nat) (r : Again) : Parts :=
  resized (.number n) ++ [.word "endResizeTo",.eq,.number r.tooShort,.semi,
    .word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.word "function",
    .lp,.rp,.lc] ++ invoke "source" namedArgs ++
  [.semi,.rc,.comma,txt "resize below resolved end",.rp,.semi] ++
  resized (.number n) ++ [.word "end",.eq] ++
  callback (resized (.number r.detachSize) ++ detach "source" ++
    [.word "return",.number r.endValue,.semi]) ++ [.semi] ++
  throws (invoke "source" [.number 0,.comma,.word "end"])
    [.comma,txt "Must verify non-detachment before final bounds check"]

def change (c : Change) (r : Option Again) : Parts :=
  let setup := if r.isSome then
      v "startResizeTo" [.number c.first] ++ v "endResizeTo" [.number c.last] ++
      v "start" (shifts (.word "startResizeTo") c.fromEnd) ++
      v "end" (shifts (.word "endResizeTo") c.toEnd)
    else v "start" (shifts (.number c.first) c.fromEnd) ++
      v "end" (shifts (.number c.last) c.toEnd)
  painted c.original c.maximum ++ setup ++
  v "dest" (invoke "source" namedArgs) ++
  compare newView (array c.expected) ++
  [.word "assert",.dot,.word "sameValue",.lp,.word "source",.dot,.word "byteLength",
    .comma,.number c.observed,.rp,.semi] ++
    match r with | some more => again c.original more | none => []

def terms : Program → Parts
  | .modify n k xs v s => modify n k xs v s
  | .change c r => change c r
  | .species n a z => species n a z
  | .detach true n a z => detached n a z
  | .detach false n a z => detaching n a z

end Read

end JsProof.Test262.BufferWindow
