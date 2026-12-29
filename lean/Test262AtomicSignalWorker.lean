import Test262AtomicSignalExpand

/-!
Read the pinned startup bindings and verify the fully expanded worker in its own Script context. Both view creation placements are allowed. The timed worker must publish the duration before the returned wait status.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSignal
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

open AtomicAgent (Merge Ordered Together Limit Notice)
open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicWoken (under timely)
open AsyncAtomicNotify (notifiedText)

open AsyncFromSync (take textToken)
open AtomicAgent (host)

def startup : Read (Bool × Option View) := fun t => do
  let t ← take [.word "const",.word "RUNNING",.eq,.number 1,.semi,
    .word "const",.word "TIMEOUT",.eq,.word "$262",.dot,.word "agent",.dot,
    .word "timeouts",.dot] t
  let ⟨.word timeout,_⟩::t := t | none
  guard (timeout = "long" ∨ timeout = "huge")
  let t ← take [.semi] t
  let (prior,t) ← match t with
    | ⟨.word "const",_⟩::_ => do
      let (v,t) ← AtomicAgent.makeView t
      pure (some v,t)
    | _ => some (none,t)
  pure ((timeout == "huge",prior),← host "start" t)

def style (huge : Bool) (v : View) :=
  if huge then Style.elapsed else if v = View.short then .renotify else .absent

theorem aligns (huge : Bool) (v : View) :
    (style huge v).delay = delay huge ∧ (style huge v).measures = huge := by
  cases huge <;> cases v <;> exact ⟨rfl,rfl⟩

def workerCall (v : View) (k : Style) (t : Tokens) :=
  let key : Lexeme := if k = Style.absent then .word "undefined" else .number 0
  take [.word "Atomics",.dot,.word "wait",.lp,.word v.name,.comma,key,.comma,
    v.literal 0,.comma,.number k.delay,.rp] t

def measured (v : View) (t : Tokens) : Option Tokens := do
  let t ← host "monotonicNow" (← take [.word "const",.word "before",.eq] t)
  let t ← take [.rp,.semi,.word "const",.word "unpark",.eq] t
  let t ← workerCall v .elapsed t
  let t ← host "monotonicNow" (← take [.semi,.word "const",.word "duration",.eq] t)
  let t ← take [.rp,.minus,.word "before",.semi] t
  let t ← take [.word "duration",.rp,.semi] (← host "report" t)
  take [.word "unpark",.rp,.semi] (← host "report" t)

def inspect (v : View) (k : Style) (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.lp,.word "sab",.rp,.lc] (← host "receiveBroadcast" t)
  let t ← take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,
    .word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number 1,
    .comma,v.literal 1,.rp,.semi] t
  let t ← if k.measures then measured v t
    else do
      let t ← workerCall v k (← host "report" t)
      take [.rp,.semi] t
  take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t)

def verify (v : View) (k : Style) (text : Text) : Option Unit := do
  let ts ← AtomicAgent.scanWorker text
  let [] ← inspect v k ts | none
  pure ()

def Worker (v : View) (k : Style) (text : Text) :=
  ∃ ts, (∀ u ∈ text, u < 128) ∧
    Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
    inspect v k ts = some []

theorem verified (ok : verify v k text = some x) : Worker v k text := by
  obtain ⟨ts,scan,inner⟩ := unpack ok
  obtain ⟨tail,read,inner⟩ := unpack inner
  cases tail with
  | cons => cases inner
  | nil =>
    obtain ⟨safe,scanned⟩ := AtomicAgent.worker_scanned scan
    exact ⟨ts,safe,scanned,read⟩

end JsProof.Test262.AtomicSignal
