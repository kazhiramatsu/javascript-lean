import Test262ReferenceVoidRun
import Test262ReferenceDeleteRead

/-!
The grammar checks the complete conditional arms including ERROR, even though the successful execution skips them. A line terminator between return and its argument would change the meaning and is not admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceVoid
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor)
open Objects.Compound
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open FunctionReturn (enter)
open StaticArrow (directive appendValue finishScript)
open ComputedReserved.Read (take)
open RelationOrder.Read (string noLine notEqual)
open ReferenceDelete.Read (diagnostic)

abbrev Tokens := RelationOrder.Tokens
def lex := RelationOrder.lex

namespace Read

def declaration : Tokens → Option (Program × Tokens)
  | .standard ⟨.word "x",_⟩::.standard ⟨.eq,_⟩::.standard ⟨.word "null",_⟩::t =>
    do pure (.bindNull,← take [.semi] t)
  | .standard ⟨.word "x",_⟩::t =>
    do pure (.bindUndef,← take [.eq,.word "undefined",.semi] t)
  | .standard ⟨.word "undefined",_⟩::.standard ⟨.semi,_⟩::t => some (.shadow,t)
  | t => do pure (.locked,← take [.word "undefined",.eq,.number 1,.semi] t)

def test (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.bang,.lp,.word name,.lp,.rp,.same,.word "void",.number 0,.rp] ts
  diagnostic [.plus,.lp,.word name,.lp,.rp,.rp] t

def tests (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "function",.word "test1",.lp,.word "x",.rp,.lc,.word "return"] ts
  noLine t
  let t ← test "test1" (← take [.word "x",.semi,.rc] t)
  let t ← take [.word "function",.word "test2",.lp,.rp,.lc,.rc] t
  pure (.tests,← test "test2" t)

def checked (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "function",.word "test",.lp,.word "arg",.rp,.lc] ts
  let t ← take [.word "if",.lp,.word "typeof",.lp,.word "arg",.rp] t
  let t ← take [.str (ascii "undefined")] (← notEqual t)
  let t ← diagnostic [.plus,.lp,.word "typeof",.lp,.word "arg",.rp,.rp] t
  pure (.checked,← take [.rc,.word "test",.lp,.rp,.semi] t)

def missing := take [.lp,.word "new",.word "Object",.lp,.rp,.rp,.dot,.word "newProperty"]

def absent (ts : Tokens) : Option (Program × Tokens) := do
  let t ← missing (← take [.word "if",.lp] ts)
  let t ← take [.word "undefined"] (← notEqual t)
  pure (.absent,← diagnostic [.plus,.lp,.lp,.word "new",.word "Object",.lp,.rp,.rp,.dot,
    .word "newProperty",.rp] t)

def operand (isVoid : Bool) :=
  if isVoid then take [.word "void",.number 0] else take [.word "undefined"]

def negated := take [.word "if",.lp,.bang,.lp]

def errorArg (ts : Tokens) : Option Tokens := do
  let (_,t) ← string (← take [.rp,.rp,.lc,.word "ERROR",.lp] ts)
  pure t

def checkType (isVoid : Bool) (ts : Tokens) : Option Tokens := do
  let t ← operand isVoid (← take [.word "typeof",.lp] (← negated ts))
  let t ← errorArg (← take [.rp,.same,.str (ascii "undefined")] t)
  let t ← operand isVoid (← take [.plus,.lp,.word "typeof",.lp] t)
  take [.rp,.rp,.rp,.semi,.rc] t

def checks (ts : Tokens) : Option (Program × Tokens) := do
  let t ← negated (← checkType true (← checkType false ts))
  let t ← errorArg (← take [.word "undefined",.same,.word "void",.number 0] t)
  pure (.voids,← take [.rp,.semi,.rc] t)

def script (ts : Tokens) : Option (Program × Tokens) :=
  match ts with
  | .standard ⟨.word "var",_⟩::t => declaration t
  | .standard ⟨.word "function",_⟩::.standard ⟨.word "test",_⟩::_ => checked ts
  | .standard ⟨.word "function",_⟩::_ => tests ts
  | .standard ⟨.word "if",_⟩::.standard ⟨.lp,_⟩::.standard ⟨.bang,_⟩::_ => checks ts
  | _ => absent ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,t⟩,seen,ok⟩ := unpack ok
    cases t <;> cases ok
    exact seen
  · intro seen
    exact repack seen rfl

end JsProof.Test262.ReferenceVoid
