import Test262ReferenceUpdateRun
import Test262ReferenceDeleteRead

/-!
All post-increments require no intervening LineTerminator, including trivia inside comments. The getter body must consist of a single post-increment and a return with a same-line operand. Every expected typeof and counter value is retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceUpdate
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects
open Objects.Compound
open WithEval (globalScope)
open AnnexProperty (allowed permit)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open Objects.Update (Position Operation)
open Compound.ArithmeticNumber (sum)
open ComputedReserved.Read (take)
open RelationOrder.Read (string noLine notEqual)
open ReferenceDelete.Read (diagnostic semi)

abbrev Tokens := RelationOrder.Tokens
def lex := RelationOrder.lex

structure Program where
  kind : Kind
  expects : List V
  deriving Lean.ToExpr, DecidableEq

namespace Read

def assertion := take [.word "assert",.dot,.word "sameValue",.lp]

def probe (globalThis : Bool) :=
  if globalThis then take [.word "this",.dot,.word "x"] else take [.word "x"]

def post (ts : Tokens) : Option Tokens := do
  noLine ts
  take [.increment] ts

def scalar (globalThis : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  let t ← if globalThis then some ts else take [.word "var",.word "x",.semi] ts
  let t ← probe globalThis (← take [.word "if",.lp] t)
  let t ← take [.word "undefined"] (← notEqual t)
  let t ← if globalThis then diagnostic [.plus,.lp,.word "this",.dot,.word "x",.rp] t
    else diagnostic [.plus,.lp,.word "x",.rp] t
  let t ← semi (← post (← probe globalThis t))
  let t ← take [.word "if",.lp,.word "x",.same,.word "undefined"] t
  pure (⟨.scalar globalThis,[]⟩,← diagnostic [] t)

def member := take [.word "__map",.dot,.word "foo"]

def update : Tokens → Option (Position × Tokens)
  | .standard ⟨.increment,_⟩::t => do pure (.before,← member t)
  | ts => do pure (.after,← post (← member ts))

def object : Tokens → Option (Bool × Tokens)
  | .standard ⟨.rc,_⟩::t => do pure (false,← semi t)
  | t => do pure (true,← take [.word "foo",.colon,.str (ascii "bar"),.rc,.semi] t)

def map (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "var",.word "__map",.eq,.lc] ts
  let (present,t) ← object t
  let (pos,t) ← if present then do
      let (pos,t) ← update t
      pure (pos,← member (← assertion (← semi t)))
    else update (← assertion t)
  let t ← take [.comma,.word "NaN"] t
  let t ← if !present && pos = .before then do
      let (_,t) ← string (← take [.comma] t)
      pure t
    else some t
  let t ← take [.rp,.semi] t
  let t ← if present then some t else do
    let t ← take [.word "if",.lp,.bang,.lp,.str (ascii "foo"),.word "in",.word "__map",.rp] t
    diagnostic [] t
  pure (⟨.map present pos,[nan]⟩,t)

def typeof (x : String) (ts : Tokens) : Option (V × Tokens) := do
  let t ← take [.word "typeof",.word x,.comma] (← assertion ts)
  let (v,t) ← string t
  let (_,t) ← string (← take [.comma] t)
  pure (.primitive (.text v),← take [.rp,.semi] t)

def getter (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "var",.word "count",.eq,.number 0,.semi,.word "Object",.dot,
    .word "defineProperties",.lp,.word "this",.comma,.lc] ts
  let t ← take [.word "x",.colon,.lc,.word "value",.colon,.number 1,.rc,.comma] t
  let t ← take [.word "y",.colon,.lc,.word "get",.lp,.rp,.lc,.word "count"] t
  let t ← take [.semi,.word "return"] (← post t)
  noLine t
  let t ← take [.number 1,.semi,.rc,.rc,.rc,.rp,.semi] t
  let (x,t) ← typeof "x" t
  let (y,t) ← typeof "y" t
  let .standard ⟨.number n,_⟩::t ← take [.word "count",.comma] (← assertion t) | none
  guard (n ≤ 2)
  pure (⟨.getter,[x,y,num n]⟩,← take [.rp,.semi] t)

def script (ts : Tokens) : Option (Program × Tokens) :=
  match ts with
  | .standard ⟨.word "var",_⟩::.standard ⟨.word "__map",_⟩::_ => map ts
  | .standard ⟨.word "var",_⟩::.standard ⟨.word "count",_⟩::_ => getter ts
  | .standard ⟨.word "var",_⟩::_ => scalar false ts
  | _ => scalar true ts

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

end JsProof.Test262.ReferenceUpdate
