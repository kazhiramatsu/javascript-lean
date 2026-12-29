import Test262BufferTargetRun
import Test262BufferSpeciesRead

/-!
Read complete property definitions on initially prototype-less bound functions,
all repeated assignments, restricted throws and the actual Reflect arguments array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferTarget
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take family ascii finish value field same)


abbrev lex := BufferBuild.lex

namespace Read

def call (ts : Tokens) : Option (Bool × Tokens) := do
  let ⟨.word c,_⟩ :: r ← take [.word "Reflect",.dot,.word "construct",.lp] ts | none
  return (← family c,← take [.comma,.lb] r)

def argsEnd (name : String) (ts : Tokens) :=
  take [.rb,.comma,.word name,.rp,.semi] ts

def parent (t : Target) (name : String) (ts : Tokens) : Option (Trial × Tokens) := do
  let (s,⟨.number n,_⟩ :: r) ← call (← take [.word "var",.word "arrayBuffer",.eq] ts) | none
  let r ← argsEnd name r
  let ⟨.word c,_⟩ :: r ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "arrayBuffer",.rp,.comma] r | none
  let id ← match c with
    | "Object" => some 5
    | "Array" => some 6
    | other => do
      let expected ← family other
      guard (s == expected)
      pure 4
  return (⟨s,t,.single n,.parent id⟩,← finish (← take [.dot,.word "prototype"] r))

def assignment (ts : Tokens) : Option (Trial × Tokens) := do
  let r ← take [.word "newTarget",.dot,.word "prototype",.eq] ts
  let (v,r) ← BufferSpecies.Read.atom r
  guard ((match v with | .object _ => false | _ => true) = true)
  parent (.primitive v) "newTarget" (← take [.semi] r)

def assignments : Nat → Bool → Tokens → Option Program
  | 0, _, _ => none
  | fuel+1, seenSymbol, ts => do
    let (t,r) ← assignment ts
    let fresh := decide (t.target = .primitive (.symbol 1))
    guard (!fresh || !seenSymbol)
    if r.isEmpty then return [t]
    return t :: (← assignments fuel (seenSymbol || fresh) r)

def fallbacks (ts : Tokens) : Option Program := do
  let r ← take [.word "function",.word "newTarget",.lp,.rp,.lc,.rc] ts
  assignments 8 false r

def bound : List Lexeme :=
  [.word "function",.lp,.rp,.lc,.rc,.dot,.word "bind",.lp,.word "null",.rp]

def define : List Lexeme :=
  [.word "Object",.dot,.word "defineProperty",.lp]

def start (ts : Tokens) :=
  take [.word "function",.word "DummyError",.lp,.rp,.lc,.rc] ts

def getKey : List Lexeme := [.comma,.str (ascii "prototype"),.comma,.lc,.word "get"]

def finishGetter (ts : Tokens) := take [.rc,.rc,.rp,.semi] ts

def boundBegin (ts : Tokens) :=
  take ([.word "var",.word "newTarget",.eq] ++ bound ++ [.semi] ++ define ++ [.word "newTarget"] ++
    getKey ++ [.colon,.word "function",.lp,.rp,.lc]) ts

def parents (ts : Tokens) : Option Program := do
  let (first,r) ← parent .object "Object" ts
  let ⟨.word "Array",false⟩ :: r ← take [.word "return"] (← boundBegin r) | none
  let r ← finishGetter (← take [.dot,.word "prototype",.semi] r)
  let (second,[]) ← parent .returnsArray "newTarget" r | none
  return [first,second]

def thrown (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩ :: r ← take [.word "throw"] ts | none
  finishGetter (← take [.word name,.lp,.rp,.semi] r)

def assertion (name : String) (ts : Tokens) :=
  take [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.word "function",.lp,.rp,.lc] ts

def endCall (ts : Tokens) : Option Unit := do
  let [] ← finish (← take [.rc] (← argsEnd "newTarget" ts)) | none

def largeValue (ts : Tokens) : Option (Nat × Tokens) := do
  if let some r := take [.number 7,.star,.number 1125899906842624] ts then return (large,r)
  let ⟨.number n,_⟩ :: r := ts | none
  return (n,r)

def largeLength (ts : Tokens) : Option Program := do
  let r ← thrown "DummyError" (← boundBegin (← start ts))
  let (s,r) ← call (← assertion "DummyError" r)
  let (n,r) ← largeValue r
  endCall r
  return [⟨s,.throwsDummy,.single n,.rejected (.thrown dummyError)⟩]

def withOptions (ts : Tokens) : Option Program := do
  let (isDummy,r) := match start ts with
    | some r => (true,r)
    | none => (false,ts)
  let r ← take ([.word "let",.word "newTarget",.eq] ++ define ++ bound ++ getKey ++ [.lp,.rp,.lc]) r
  let r ← thrown (if isDummy then "DummyError" else "Test262Error") r
  let r ← assertion (if isDummy then "DummyError" else "RangeError") r
  let ⟨.number n,_⟩ :: r ← take [.word "let",.word "byteLength",.eq] r | none
  let (m,r) ← largeValue (← take [.semi,.word "let",.word "options",.eq,
    .lc,.word "maxByteLength",.colon] r)
  let r := (take [.comma] r).getD r
  let (s,r) ← call (← take [.rc,.semi] r)
  let (argv,r) := match take [.word "byteLength",.comma,.word "options"] r with
    | some t => (Arguments.fields n m,t)
    | none => (Arguments.unused n m,r)
  endCall r
  let target := if isDummy then Target.throwsDummy else .throwsTest
  let expected := if isDummy then Build.Error.thrown dummyError else .range
  return [⟨s,target,argv,.rejected expected⟩]

end Read

def parse (ts : Tokens) : Option Program :=
  Read.fallbacks ts <|> Read.parents ts <|> Read.largeLength ts <|> Read.withOptions ts

end JsProof.Test262.BufferTarget
