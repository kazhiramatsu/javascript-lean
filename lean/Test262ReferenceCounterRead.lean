import Test262ReferenceCounterRun
import Test262ReferenceDeleteRead

/-!
The reader checks the actual binding, both call sites, the no-line-terminator restriction on postfix increment and every diagnostic suffix. The small comparison operands are retained independently of the expected arithmetic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceCounter
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects
open ReferenceFields (World get write hooks)

open ComputedReserved.Read (take)
open RelationOrder.Read (string noLine notEqual)
open ReferenceDelete.Read (diagnostic semi)

abbrev Tokens := RelationOrder.Tokens
def lex := RelationOrder.lex

namespace Read

def init : Tokens → Option (Site × Tokens)
  | .standard ⟨.word "this",_⟩::.standard ⟨.dot,_⟩::.standard ⟨.word "count",_⟩::t => do
    let t ← take [.eq,.number 0,.semi,.word "var",.word "testScreen",.eq,.lc] t
    pure (.literal,← take [.word "touch",.colon] t)
  | .standard ⟨.word "this",_⟩::t => do
    let t ← take [.dot,.word "position",.eq,.number 0,.semi,.word "var",.word "seat"] t
    pure (.member,← take [.eq,.lc,.rc,.semi,.word "seat",.lb,.str (ascii "move"),.rb,.eq] t)
  | .standard ⟨.word "var",_⟩::.standard ⟨.word "count",_⟩::t => do
    pure (.declared,← take [.eq,.number 0,.semi,.word "var",.word "knock",.eq] t)
  | t => do
    let t ← take [.word "var",.word "__count",.eq,.number 0,.semi,.word "this"] t
    pure (.assigned,← take [.lb,.str (ascii "beep"),.rb,.eq] t)

def observe (x : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "if",.lp,.word x] ts
  let .standard ⟨.number n,_⟩::t ← notEqual t | none
  guard (n ≤ 2)
  pure (n,← diagnostic [.plus,.lp,.word x,.rp] t)

def counter (ts : Tokens) : Option (Program × Tokens) := do
  let (s,t) ← init ts
  let t ← take [.word "function",.lp,.rp,.lc,.word s.counter] t
  noLine t
  let t ← take [.increment,.rc] t
  let t ← if s = .literal then take [.rc,.semi] t else semi t
  let t ← match s.owner with
    | some x => take [.word x,.dot] t
    | none => some t
  let (a,t) ← observe s.counter (← take [.word s.method,.lp,.rp,.semi] t)
  let t ← take [.word (s.owner.getD "this"),.lb,.str (ascii s.method),.rb,.lp,.rp,.semi] t
  let (b,t) ← observe s.counter t
  pure (.counter s a b,t)

def params (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "var",.word "n",.eq,.number 1,.semi,.word "var",.word "m",.eq,.word "n",.semi] ts
  let t ← take [.word "function",.word fname,.lp,.word "first",.comma,.word "second",.rp,.lc] t
  let t ← take [.word "first",.addEq,.word "second",.semi,.rc] t
  let (n,t) ← observe "m" (← take [.word fname,.lp,.word "n",.comma,.word "m",.rp,.semi] t)
  pure (.parameters n,t)

def script (ts : Tokens) := counter ts <|> params ts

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

end JsProof.Test262.ReferenceCounter
