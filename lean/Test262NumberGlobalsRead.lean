import Test262NumberGlobalsRun
import Test262StringPairRead

/-!
The fixed reference grammar names NaN, Infinity and Number.NaN. It admits only var declarations, simple assignments and strict equality checks in a fully parsed Test262Error branch. Both 1 and 1.0 decode to the same exact integer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberGlobals
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor Heap Calls Outcome)
open AnnexProperty (allowed permit)

abbrev Tokens := Runtime.Tokens
def lex := StringPair.lex

namespace Parser
open AsyncFromSync (take textToken tight)

def binding : Tokens → Option (Binding × Tokens)
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.word "Infinity",_⟩::t => some (.infinity,t)
  | _ => none

def target : Tokens → Option (Target × Tokens)
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word "NaN",_⟩::t => some (.numberNaN,t)
  | t => do
    let (b,t) ← binding t
    pure (.global b,t)

def rhs : Tokens → Option (Expr × Tokens)
  | ⟨.number n,_⟩::t | ⟨.tenths n 0,_⟩::t => some (.number n,t)
  | ⟨.word "true",_⟩::t => some (.boolean true,t)
  | ⟨.word "false",_⟩::t => some (.boolean false,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | t => do
    let (x,t) ← target t
    pure (.access x,t)

def assignment (t : Tokens) : Option (Expr × Tokens) := do
  let (value,t) ← rhs (← take [.eq] t)
  pure (value,← take [.semi] t)

def bad (t : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc,.word "throw"] t
  let t ← take [.word "new",.word "Test262Error",.lp] (← tight t)
  let (_,t) ← textToken t
  take [.rp,.semi,.rc] t

def statement : Tokens → Option (Statement × Tokens)
  | ⟨.word "var",_⟩::t => do
    let (x,t) ← binding t
    match t with
    | ⟨.semi,_⟩::u => pure (.bare x,u)
    | _ =>
      let (v,u) ← assignment t
      pure (.initialized x v,u)
  | ⟨.word "if",_⟩::⟨.lp,_⟩::t => do
    let (x,t) ← target t
    let (v,t) ← rhs (← take [.same] t)
    pure (.ensure x v,← bad t)
  | t => do
    let (x,t) ← target t
    let (v,t) ← assignment t
    pure (.assign x v,t)

def statements : Nat → Tokens → Option Program
  | _, [] => some []
  | 0,_ => none
  | n+1,t => do
    let (s,u) ← statement t
    pure (s::(← statements n u))

end Parser

def parse (ts : Tokens) : Option Program := do
  let p ← Parser.statements 32 ts
  guard (!p.isEmpty)
  pure p

end JsProof.Test262.NumberGlobals
