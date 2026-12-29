import Test262AtomicBatchStart
import Test262AtomicBatchRun

/-!
The waiting target and the count expression are checked independently. Direct observations keep their loop multiplicity. Sorted observations retain the exact index and asserted text at every position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicBatch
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

open AtomicRetry (Notice Arg)


open AtomicAgent (host)
open AsyncFromSync (take textToken)
open AsyncAtomicPair (annotation)

def allocation (k : Kind) (t : Tokens) : Option Tokens :=
  let v := k.view
  match k with
  | .nan true => some t
  | .nan false | .mixed => AtomicRetry.buffer v 4 t
  | _ =>
    take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,
      .word "new",.word "SharedArrayBuffer",.lp,.word v.ctor,.dot,
      .word "BYTES_PER_ELEMENT",.star,.word "BUFFER_SIZE",.rp,.rp,.semi] t

def broadcast (k : Kind) (t : Tokens) : Option Tokens := do
  let v := k.view
  let t ← take [.word v.name,.rp,.semi] (← host "safeBroadcast" (← allocation k t))
  let goal : Lexeme := match k with
    | .nan _ => v.literal 1
    | _ => .word "NUMAGENT"
  let t ← take [.word v.name,.comma,.word "RUNNING",.comma,goal,.rp,.semi] (← host "waitUntil" t)
  take [.rp,.semi] (← host "tryYield" t)

def indexToken : Kind → Lexeme
  | .nan _ => .number 0
  | _ => .word "WAIT_INDEX"

def countTokens : Kind → List Lexeme
  | .labels true => [.comma,.word "undefined"]
  | .mixed => [.comma,.word "NOTIFYCOUNT"]
  | _ => []

def claim (k : Kind) (t : Tokens) : Option (Nat × Tokens) := do
  let t ← take ([.word "Atomics",.dot,.word "notify",.lp,.word k.view.name,.comma,indexToken k] ++
    countTokens k ++ [.rp,.comma]) (← AtomicImmediate.same t)
  match k,t with
  | .nan _,⟨.number n,_⟩::rest => pure (n,← annotation rest)
  | .nan _,_ => none
  | .mixed,_ => pure (2,← annotation (← take [.word "NOTIFYCOUNT"] t))
  | _,_ => pure (k.agents.length,← annotation (← take [.word "NUMAGENT"] t))

def direct (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← take [.rp,.comma] (← host "getReport" (← AtomicImmediate.same t)))
  pure (s,← annotation t)

def elements : Nat → Nat → Read (List Text)
  | 0,_,t => some ([],t)
  | n+1,i,t => do
    let t ← take [.word "reports",.lb,.number i,.rb,.comma] (← AtomicImmediate.same t)
    let (s,t) ← textToken t
    let (ss,rest) ← elements n (i+1) (← annotation t)
    pure (s::ss,rest)

def checks (k : Kind) (t : Tokens) : Option (List Text × Tokens) := do
  match k with
  | .nan _ =>
    let (s,rest) ← direct t
    pure ([s],rest)
  | .common =>
    let (s,t) ← direct (← loop t)
    pure (List.replicate k.agents.length s,← take [.rc] t)
  | .mixed | .labels _ =>
    let t ← loop (← take [.word "const",.word "reports",.eq,.lb,.rb,.semi] t)
    let t ← host "getReport" (← take [.word "reports",.dot,.word "push",.lp] t)
    let t ← take [.rp,.rp,.semi,.rc,.word "reports",.dot,.word "sort",.lp,.rp,.semi] t
    elements k.agents.length 0 t

def parse (t : Tokens) : Option Program := do
  let k ← identify t
  let u ← setup k t
  let (_,w) ← scripts k u
  let rest ← broadcast k w
  let (n,r) ← claim k rest
  let (items,[]) ← checks k r | none
  pure ⟨k,n,items⟩

def Spawned (t : Tokens) (p : Program) (s : Scripts) :=
  ∃ u w rest r, identify t = some p.kind ∧ setup p.kind t = some u ∧
    Children p.kind u s w ∧ broadcast p.kind w = some rest ∧
    claim p.kind rest = some (p.claim,r) ∧ checks p.kind r = some (p.reports,[])

theorem consumed (ok : parse t = some p) : ∃ s, Spawned t p s := by
  obtain ⟨_,form,ok⟩ := unpack ok
  obtain ⟨u,header,ok⟩ := unpack ok
  obtain ⟨⟨s,w⟩,kids,ok⟩ := unpack ok
  obtain ⟨rest,broad,ok⟩ := unpack ok
  obtain ⟨⟨_,r⟩,count,ok⟩ := unpack ok
  obtain ⟨⟨_,left⟩,read,ok⟩ := unpack ok
  cases left <;> cases ok
  exact ⟨s,u,w,rest,r,form,header,children kids,broad,count,read⟩

end JsProof.Test262.AtomicBatch
