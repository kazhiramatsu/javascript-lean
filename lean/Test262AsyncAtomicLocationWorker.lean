import Test262AsyncAtomicLocationIndex

/-!
Template interpolation uses the actual decimal spelling of the counter index four. Both cooked worker strings are scanned independently and consumed up to the final semicolon.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

open TemplateValues.Read (segment)
open AsyncFromSync (take tight)
open AtomicAgent (host)

def binding (name : String) : Option Text := if name = "RUNNING" then some (ascii "4") else none

theorem bound (ok : binding name = some value) :
    name = "RUNNING" ∧ NumberText.render (.ofNat 4) = some value := by
  rw [binding] at ok
  split at ok
  next same =>
    cases ok
    exact ⟨same,by kernel_rfl⟩
  next => cases ok

def expand : Nat → Bool → Read Text
  | 0,_,_ => none
  | n+1,head,t => do
    let ((s,stop),tail) ← segment head t
    let chunk ← s.cooked
    match stop with
    | .final => pure (chunk,tail)
    | .hole =>
      let ⟨.word name,_⟩::tail := tail | none
      let value ← binding name
      let (more,rest) ← expand n false tail
      pure (chunk ++ (value ++ more),rest)

inductive Expanded : Bool → Tokens → Text → Tokens → Prop where
  | done : segment head t = some ((s,.final),rest) → s.cooked = some chunk →
      Expanded head t chunk rest
  | next : segment head t = some ((s,.hole),⟨.word name,line⟩::tail) →
      s.cooked = some chunk → binding name = some value →
      Expanded false tail more rest →
      Expanded head t (chunk ++ (value ++ more)) rest

theorem expanded (ok : expand fuel head t = some (code,rest)) :
    Expanded head t code rest := by
  induction fuel generalizing head t code rest with
  | zero => cases ok
  | succ fuel ih =>
    rw [expand] at ok
    obtain ⟨⟨⟨s,k⟩,tail⟩,step,ok⟩ := unpack ok
    obtain ⟨chunk,cooked,ok⟩ := unpack ok
    cases k with
    | final => cases ok; exact .done step cooked
    | hole =>
      dsimp only at ok
      split at ok
      next name line tail =>
        obtain ⟨value,bind,ok⟩ := unpack ok
        obtain ⟨⟨more,remaining⟩,nested,ok⟩ := unpack ok
        cases ok
        exact .next step cooked bind (ih nested)
      next => cases ok


def worker (v : View) (x : Agent) (t : Tokens) : Option Tokens := do
  let t ← take [.word "async"] (← host "receiveBroadcast" t)
  let t ← take [.lp,.word "sab",.rp] (← tight t)
  let t ← take [.arrow,.lc] (← tight t)
  let t ← take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,
    .word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number 4,
    .comma,v.literal 1,.rp,.semi] t
  let t ← take [.word "await",.word "Atomics",.dot,.word "waitAsync",
    .lp,.word v.name,.comma,.number (position x),.comma,v.literal 0,.comma,
    .word "Infinity",.rp,.dot,.word "value",.rp,.semi] (← host "report" t)
  take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t)

def verify (v : View) (x : Agent) (text : Text) : Option Unit := do
  let ts ← AtomicAgent.scanWorker text
  let [] ← worker v x ts | none
  pure ()

def Verified (v : View) (x : Agent) (text : Text) :=
  (∀ u ∈ text, u < 128) ∧ ∃ ts,
    Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
    worker v x ts = some []

theorem verified (ok : verify v x text = some result) : Verified v x text := by
  obtain ⟨ts,scan,inner⟩ := unpack ok
  obtain ⟨tail,read,inner⟩ := unpack inner
  cases tail <;> cases inner
  obtain ⟨safe,workerTokens⟩ := AtomicAgent.worker_scanned scan
  exact ⟨safe,ts,workerTokens,read⟩

end JsProof.Test262.AsyncAtomicLocation
