import Test262AtomicSuspendRun

/-!
Read direct wait calls, declarations and assertion text. A line terminator after return cannot supply the claimed primitive. Bound names, timeout receiver kinds and BigInt operands remain explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSuspend
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Notice Steps initial Finished)
open AtomicImmediate (Delay clamp Receiver)
open AsyncFromSync (take tight textToken)
open AtomicAgent (host makeView)

abbrev lex := AtomicAgent.lex

def atom : Read Atom
  | ⟨.word "null",_⟩::t => some (.nil,t)
  | ⟨.word "false",_⟩::t => some (.off,t)
  | ⟨.word "true",_⟩::t => some (.on,t)
  | ⟨.number 0,_⟩::t => some (.zero,t)
  | ⟨.minus,_⟩::⟨.number 1,_⟩::t => some (.negative,t)
  | ⟨.minus,_⟩::⟨.number 5,_⟩::t => some (.minusFive,t)
  | ⟨.str s,_⟩::t => if s = ascii "0" then some (.stringZero,t) else none
  | _ => none

def arg : Read Arg
  | ⟨.word "valueOf",_⟩::t => some (.name .valueOf,t)
  | ⟨.word "toString",_⟩::t => some (.name .toString,t)
  | ⟨.word "toPrimitive",_⟩::t => some (.name .toPrimitive,t)
  | t => do
    let (a,tail) ← atom t
    pure (.literal a,tail)

def binding (r : Receiver) : Read (Option Atom) := fun ts => do
  match ts with
  | ⟨.word "const",_⟩::⟨.word name,_⟩::t =>
    if name != r.label then pure (none,ts)
    else do
      let t ← take [.eq,.lc] t
      let t ← if r = Receiver.toPrimitive then
          take [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] t
        else take [.word r.label] t
      let t ← take [.colon,.word "function",.lp,.rp,.lc,.word "return"] t
      let (a,t) ← atom (← tight t)
      pure (some a,← take [.semi,.rc,.rc,.semi] t)
  | _ => pure (none,ts)

def declarations : Read Bindings := fun t => do
  let (valueOf,t) ← binding .valueOf t
  let (toString,t) ← binding .toString t
  let (toPrimitive,t) ← binding .toPrimitive t
  pure (⟨valueOf,toString,toPrimitive⟩,t)

def call (v : View) : Read Arg := fun t => do
  let t ← take [.word "Atomics",.dot,.word "wait",.lp,.word v.name,.comma,.number 0,
    .comma,v.literal 0,.comma] t
  let (input,t) ← arg t
  pure (input,← take [.rp] t)

def direct (v : View) : Read (Arg × Text) := fun ts => do
  let (a,t) ← call v (← AtomicImmediate.same ts)
  let (answer,t) ← textToken (← take [.comma] t)
  let (_,t) ← textToken (← take [.comma] t)
  pure ((a,answer),← take [.rp,.semi] t)

def directList (v : View) : Nat → Read (List (Arg × Text))
  | 0,_ => none
  | _+1,[] => some ([],[])
  | n+1,t => do
    let (probe,t) ← direct v t
    let (others,t) ← directList v n t
    pure (probe::others,t)

def readDirect : Read Program := fun ts => do
  let (v,t) ← makeView ts
  let (env,t) ← declarations t
  let (ps,t) ← directList v (t.length+1) t
  guard (!ps.isEmpty)
  pure (⟨v,⟨env,ps.map Prod.fst⟩,ps.map Prod.snd,none⟩,t)

end JsProof.Test262.AtomicSuspend
