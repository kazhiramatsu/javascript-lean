import Test262CallTailTrace

/-!
A narrow grammar of six ordinary tail call forms. The recursive body is strict through its enclosing Script or its own literal directive. Return operands enforce the line terminator restriction and the base assignment requires an explicit or inserted semicolon. Only the exact small local declaration is accepted as evaluated code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallTail
open Values (Number Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects (Object Descriptor ObjectId)
open Objects.Compound
open EvalCells (Memory Heap)
open WithEval (environment globalScope)
open JsProof.Test262.Runtime (Tokens)
open TemplateTail (Stack Label Within perform minusOne test_zero predecessor limit)

open FunctionNew.Read (Reader)
open AsyncFromSync (take start finish)

/-- Reject escapes anywhere in this tiny profile. In particular a
StringLiteral whose *cooked* value is use strict is insufficient. -/
def lex (body : String) : JsProof.Result Tokens :=
  if (bytes body).any (fun c => c.toNat == 92) then
    reject "tail-call" "raw escape is outside this Script profile"
  else AsyncFromSync.lexAll body

theorem lexical (ok : lex body = .ok ts) :
    (bytes body).any (fun c => c.toNat == 92) = false ∧
    JsProof.Test262.Runtime.Lex.Scanned false false (bytes body) ts := by
  unfold lex at ok
  cases raw : (bytes body).any (fun c => c.toNat == 92) with
  | true => rw [raw] at ok; cases ok
  | false => rw [raw] at ok; exact ⟨rfl,AsyncFromSync.scanned ok⟩

namespace Read

def testZero (t : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "n",.same,.number 0,.rp,.lc,
    .word "callCount",.addEq,.number 1] t
  take [.word "return",.semi,.rc] (← finish t)

def args := take [.lp,.word "n",.minus,.number 1,.rp,.semi,.rc]

def target : Reader Program
  | ⟨.word "function",_⟩::t => do
    let t ← start "return" (← take [.word "getF",.lp,.rp,.lc] t)
    let t ← start "return" (← take [.word "f",.semi,.rc] t)
    pure (.factory,← args (← take [.word "getF",.lp,.rp] t))
  | t => do
    pure (.self,← args (← take [.word "f"] (← start "return" t)))

def strictBody (t : Tokens) : Option Tokens := do
  let t ← take [.lp,.word "n",.rp,.lc,.str (ascii "use strict"),.semi] t
  let t ← start "return" (← testZero t)
  args (← take [.word "eval"] t)

def invoke := take [.word "f",.lp,.word "$MAX_ITERATIONS",.rp,.semi]

def assignment := take [.word "eval",.eq,.word "f",.semi]

def setup : Reader Program
  | ⟨.word "eval",_⟩::t => do
    pure (.dynamic,← take [.lp,.str (ascii "var eval = f;"),.rp,.semi] t)
  | t => do
    pure (.localAlias,← assignment (← take [.word "var"] t))

def main : Reader Program
  | ⟨.lp,_⟩::⟨.word "function",_⟩::⟨.word "f",_⟩::t => do
    let (p,t) ← target (← testZero (← take [.lp,.word "n",.rp,.lc] t))
    pure (p,← take [.lp,.word "$MAX_ITERATIONS",.rp,.rp,.semi] t)
  | ⟨.lp,_⟩::⟨.word "function",_⟩::t => do
    let t ← strictBody (← take [.lp,.rp,.lc,.word "function",.word "f"] t)
    let (p,t) ← setup t
    pure (p,← take [.rc,.rp,.lp,.rp,.semi] (← invoke t))
  | ⟨.word "function",_⟩::t => do
    let t ← strictBody (← take [.word "f"] t)
    pure (.globalAlias,← invoke (← assignment t))
  | t => do
    let t ← take [.word "var",.word "f",.comma,.word "scope",.eq,.lc,.rc,.semi,
      .word "with",.lp,.word "scope",.rp,.lc,.word "f",.eq,.word "function"] t
    -- A right brace terminates the assignment by ASI (ES2025 §12.10.1).
    -- The brace still belongs to with and must be consumed.
    let t ← finish (← strictBody t)
    let t ← take [.rc,.word "scope",.dot] t
    pure (.viaWith,← invoke (← assignment t))

def script : Reader Program := fun ts => do
  let t ← take [.word "var",.word "callCount",.eq,.number 0,.semi] ts
  let (p,t) ← main t
  pure (p,← take [.word "assert",.dot,.word "sameValue",.lp,.word "callCount",.comma,
    .number 1,.rp,.semi] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,rest⟩,seen,ok⟩ := unpack ok
    cases rest with
    | nil => cases ok; exact seen
    | cons => cases ok
  · exact fun seen => repack seen rfl

theorem inner : ∃ ts, AsyncFromSync.lexAll "var eval = f;" = .ok ts ∧
    take [.word "var",.word "eval",.eq,.word "f",.semi] ts = some [] :=
  ⟨_,rfl,rfl⟩

end JsProof.Test262.CallTail
