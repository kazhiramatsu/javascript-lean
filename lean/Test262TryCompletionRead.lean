import Test262TryCompletionLoop
import Test262WhileEvalLex
import Test262TryLoopLex

/-!
Keep each direct-eval string in the outer syntax. The inner reader consumes the independently scanned complete ASCII string including each expression after an abrupt transfer. Empty statements after try are explicit. No binding declarations or other uses of eval are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCompletion
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take finish textToken)
open JsProof.Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open TryLoop (integer Reader)

def number : Reader Datum := fun ts => do
  let (n,ts) ← integer ts
  pure (.number (.ofInt n),ts)

def expected : Reader Datum := fun ts => do
  if let some ts := take [.word "undefined"] ts then return (.undef,ts)
  number ts

def attemptBody : Reader Attempt := fun ts => do
  if let some ts := take [.lb,.rb,.dot,.word "x",.dot,.word "x"] ts then
    return (.invalidAccess,ts)
  let (v,ts) ← number ts
  pure (.data v,ts)

def transfer : Reader Transfer := fun ts => do
  if let some ts := take [.word "break",.semi] ts then return (.stop,ts)
  pure (.next,← take [.word "continue",.semi] ts)

def carried : Reader (Option Datum) := fun ts => do
  if let some (v,ts) := number ts then return (some v,← take [.semi] ts)
  pure (none,ts)

def rest : Reader (Option Datum) := fun ts => do
  if let some ts := take [.rc] ts then return (none,ts)
  let (v,ts) ← number ts
  pure (some v,← take [.rc] (← finish ts))

def inner (ts : Tokens) : Option Script := do
  let (lead,ts) ← number ts
  let (prior,ts) ← number (← take [.semi,.word "do",.lc] ts)
  let (body,ts) ← attemptBody (← take [.semi,.word "try",.lc] ts)
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] (← finish ts)
  let (rescue,ts) ← number ts
  let ts ← take [.rc,.word "finally",.lc] (← finish ts)
  let (value,ts) ← carried ts
  let (jump,ts) ← transfer ts
  let (after,ts) ← number ts
  let (tail,ts) ← rest (← take [.rc,.semi] (← finish ts))
  let [] ← take [.word "while",.lp,.word "false",.rp,.semi] ts | none
  pure ⟨lead,prior,body,rescue,value,jump,after,tail⟩

structure Probe where
  input : Text
  want : Datum
  deriving Lean.ToExpr

abbrev lex := WhileEval.lex
abbrev Program := List Probe

def one : Reader Probe := fun ts => do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "eval",.lp] ts
  let (src,ts) ← textToken ts
  let (want,ts) ← expected (← take [.rp,.comma] ts)
  pure (⟨src,want⟩,← take [.rp,.semi] ts)

def tail : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (p,ts) ← one ts
    pure (p::(← tail n ts))

def parse (ts : Tokens) : Option Program := do
  let (p,ts) ← one ts
  pure (p::(← tail 15 ts))

theorem decoded {s ts} (yes : WhileEval.decode s = some ts) :
    (ScopeEval.Inner.code s).map Char.toNat = s ∧
      WhileEval.Scanned false (ScopeEval.Inner.code s) ts := by
  obtain ⟨_,_,next⟩ := unpack yes
  obtain ⟨_,same,done⟩ := unpack next
  exact ⟨ScopeEval.allowed same,WhileEval.scanned done⟩

end JsProof.Test262.TryCompletion
