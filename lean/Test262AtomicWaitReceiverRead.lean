import Test262AtomicWaitReceiverSyntax

/-!
The optional Float16Array assertion is a whole conditional block. The callback receiver may refer to a prior declaration, allocate a view sharing the outer block, or create a new empty view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitReceiver
open Objects.TypedArrays (Element Fixed Witness Capacity)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open AtomicAccess (Target Request Location Fault Read)
open TypedArrayStates (Layout targetId bufferId)

open AsyncFromSync (take)

def conditional : Read Bool
  | ⟨.word "if",_⟩::t => do
    let t ← take [.lp,.word "typeof",.word "Float16Array",.word "!=="] t
    pure (true,← take [.str (ascii "undefined"),.rp,.lc] t)
  | t => some (false,t)

def localArray : Read (Option ArraySpec)
  | ⟨.word "const",_⟩::t => do
    let (v,t) ← arraySpec (← take [.word "view",.eq] t)
    pure (some v,t)
  | t => some (none,t)

def receiver : Read Receiver
  | ⟨.word "view",_⟩::t => some (.localView,t)
  | ⟨.word "new",_⟩::⟨.word cls,_⟩::⟨.lp,_⟩::t => do
    let e ← typed cls
    match t with
    | ⟨.rp,_⟩::more => pure (.empty e,more)
    | ⟨.word "sab",_⟩::⟨.rp,_⟩::more => pure (.over true e,more)
    | ⟨.word "nonsab",_⟩::⟨.rp,_⟩::more => pure (.over false e,more)
    | _ => none
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.other .object,t)
  | ⟨.word "null",_⟩::t => some (.other .null,t)
  | ⟨.word "undefined",_⟩::t => some (.other .undef,t)
  | ⟨.word "true",_⟩::t => some (.other .yes,t)
  | ⟨.word "false",_⟩::t => some (.other .no,t)
  | ⟨.str x,_⟩::t =>
    if x = ascii "***string***" then some (.other .string,t) else none
  | ⟨.word "Number",_⟩::t => do
    pure (.other .infinity,← take [.dot,.word "NEGATIVE_INFINITY"] t)
  | ⟨.word "Symbol",_⟩::t => do
    pure (.other .symbol,← take [.lp,.str (ascii "***symbol***"),.rp] t)
  | ⟨.word s,_⟩::t => do pure (.bound (← viewName s),t)
  | _ => none

def payload : Read Payload
  | ⟨.word "poisoned",_⟩::⟨.comma,_⟩::⟨.word "poisoned",_⟩::t =>
    match t with
    | ⟨.comma,_⟩::⟨.word "poisoned",_⟩::more => some (.triplePoison,more)
    | _ => some (.doublePoison,t)
  | ⟨.number 0,_⟩::⟨.comma,_⟩::⟨.number 0,_⟩::t =>
    match t with
    | ⟨.comma,_⟩::⟨.number 0,_⟩::more => some (.tripleZero,more)
    | _ => some (.doubleZero,t)
  | ⟨.number 0,_⟩::⟨.comma,_⟩::⟨.word "0n",_⟩::t => do
    pure (.tripleBig,← take [.comma,.number 0] t)
  | _ => none

def probe : Read Probe := fun t => do
  let (optional,t) ← conditional t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] t
  let (fresh,t) ← localArray (← AtomicWaitGate.callback t)
  let ⟨.word method,_⟩::t ← take [.word "Atomics",.dot] t | none
  let op ← AtomicAccess.opName method
  let (actual,t) ← receiver (← take [.lp] t)
  let (args,t) ← payload (← take [.comma] t)
  let (msg,t) ← AtomicWaitGate.message (← take [.rp,.semi,.rc] t)
  let t ← take [.rp,.semi] t
  let t ← if optional then take [.rc] t else some t
  pure (⟨optional,fresh,op,actual,args,msg⟩,t)

def probes : Nat → Read (List Probe)
  | _,[] => some ([],[])
  | 0,_ => none
  | fuel+1,t => do
    let (head,t) ← probe t
    let (tail,t) ← probes fuel t
    pure (head::tail,t)

def readProgram : Read Program := fun t => do
  let (ctx,t) ← readContext t
  let (tests,t) ← probes 12 t
  guard (!tests.isEmpty)
  pure (⟨ctx,tests⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicWaitReceiver
