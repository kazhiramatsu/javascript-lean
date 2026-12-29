import Test262AtomicWaitGateSyntax

/-!
Each callback is parameterless. All arguments are bound even when validation will reject the receiver. A missing binding would be a ReferenceError before entering the builtin.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitGate
open Objects.TypedArrays (Element Fixed Witness)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)

open AsyncFromSync (take textToken tight)

def callTail (op : String) : Read Tail := fun t => do
  let (value,t) ← operand t
  if op == "notify" then pure (.notify value,t) else
    guard (op == "wait" || op == "waitAsync")
    let (timeout,t) ← operand (← take [.comma] t)
    pure (.wait (op == "waitAsync") value timeout,t)

def readCall (l : Layout) : Read Call := fun t => do
  let ⟨.word method,_⟩::t ← take [.word "Atomics",.dot] t | none
  let (x,t) ← operand (← take [.lp,.word l.name,.comma] t)
  let (tail,t) ← callTail method (← take [.comma] t)
  pure (⟨x,tail⟩,← take [.rp] t)

def fault : Read Fault
  | ⟨.word "Test262Error",_⟩::t => some (.test262Error,t)
  | ⟨.word "TypeError",_⟩::t => some (.typeError,t)
  | ⟨.word "RangeError",_⟩::t => some (.rangeError,t)
  | _ => none

def callback : Tokens → Option Tokens
  | ⟨.word "function",_⟩::t => take [.lp,.rp,.lc] t
  | ⟨.lp,_⟩::⟨.rp,_⟩::t => do take [.arrow,.lc] (← tight t)
  | _ => none

def message : Read (Option Text)
  | ⟨.comma,_⟩::⟨.str s,_⟩::t => some (some s,t)
  | t => some (none,t)

def probe (l : Layout) : Read Probe := fun t => do
  let t ← take [.word "assert",.dot] t
  match t with
  | ⟨.word "throws",_⟩::⟨.lp,_⟩::t =>
    let (expected,t) ← fault t
    let (call,t) ← readCall l (← callback (← take [.comma] t))
    let (msg,t) ← message (← take [.semi,.rc] t)
    pure (⟨call,.raised expected,msg⟩,← take [.rp,.semi] t)
  | ⟨.word "sameValue",_⟩::⟨.lp,_⟩::t =>
    let (call,t) ← readCall l t
    let (msg,t) ← message (← take [.comma,.number 0] t)
    pure (⟨call,.zero,msg⟩,← take [.rp,.semi] t)
  | _ => none

def probes (l : Layout) : Nat → Read (List Probe)
  | _,[] => some ([],[])
  | 0,_ => none
  | fuel+1,t => do
    let (p,t) ← probe l t
    let (rest,t) ← probes l fuel t
    pure (p::rest,t)

def readProgram : Read Program := fun t => do
  let (header,t) ← announce t
  let (view,t) ← readLayout t
  let (defs,t) ← declarations t
  let (tests,t) ← probes view 8 t
  guard (!tests.isEmpty)
  pure (⟨⟨header,view,defs⟩,tests⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicWaitGate
