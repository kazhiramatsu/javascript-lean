import Test262AtomicRetryRun
import Test262AsyncAtomicBoundaryLex

/-!
Evaluate the cooked templates using only the declared numeric environment. Scan the generated ASCII Script as a whole, including comments and identifier boundaries, and check each blocking call at its original position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

open TemplateValues.Read (segment)
open AsyncFromSync (take)
open AtomicAgent (host)

def lex := AsyncAtomicBoundary.lex

def binding (c : Client) : String → Option Text
  | "RUNNING" => some (NumberText.spelling (.ofNat c.running))
  | "WAIT_INDEX" => if c = .pair .shared then some (ascii "0") else none
  | _ => none

theorem rendered (c : Client) :
    NumberText.render (.ofNat c.running) = binding c "RUNNING" := by
  cases c with
  | idle => kernel_rfl
  | pair m =>
    cases m with
    | shared => kernel_rfl
    | split v => cases v <;> kernel_rfl

theorem zero_index :
    NumberText.render (.ofNat 0) = binding (.pair .shared) "WAIT_INDEX" := by kernel_rfl

def expand (c : Client) : Nat → Bool → Read Text
  | 0,_,_ => none
  | n+1,head,t => do
    let ((s,stop),tail) ← segment head t
    let chunk ← s.cooked
    match stop with
    | .final => pure (chunk,tail)
    | .hole =>
      let ⟨.word name,_⟩::tail := tail | none
      let value ← binding c name
      let (more,rest) ← expand c n false tail
      pure (chunk ++ (value ++ more),rest)

inductive Expanded (c : Client) : Bool → Tokens → Text → Tokens → Prop where
  | done : segment head t = some ((s,.final),rest) → s.cooked = some chunk →
      Expanded c head t chunk rest
  | next : segment head t = some ((s,.hole),⟨.word name,line⟩::tail) →
      s.cooked = some chunk → binding c name = some value →
      Expanded c false tail more rest →
      Expanded c head t (chunk ++ (value ++ more)) rest

theorem expanded (ok : expand c fuel head t = some (code,rest)) :
    Expanded c head t code rest := by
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


def pause (m : Mode) (x : Agent) (ts : Tokens) : Option Tokens := do
  let v := m.view
  let call := [.word "Atomics",.dot,.word "wait",.lp,.word v.name,.comma,
    .number (m.index x),.comma,v.literal 0]
  match m with
  | .shared =>
    let t ← take [.word "var",.word "status",.eq] ts
    let t ← take [.rp,.semi] (← take call t)
    take [.word "status",.rp,.semi] (← host "report" t)
  | .split _ =>
    let t ← take call (← host "report" ts)
    take [.comma,.word "Infinity",.rp,.rp,.semi] t

def worker (c : Client) (x : Agent) (t : Tokens) : Option Tokens := do
  let v := c.view
  let t ← take [.word "function",.lp,.word "sab",.rp,.lc] (← host "receiveBroadcast" t)
  let t ← take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,
    .word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,
    .number c.running,.comma,v.literal 1,.rp,.semi] t
  let t ← match c with
    | .idle => some t
    | .pair m => pause m x t
  take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t)

def verifyChild (c : Client) (x : Agent) (text : Text) : Option Unit := do
  let ts ← AtomicAgent.scanWorker text
  let [] ← worker c x ts | none
  pure ()

def Verified (c : Client) (x : Agent) (text : Text) :=
  (∀ u ∈ text, u < 128) ∧ ∃ ts,
    Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
    worker c x ts = some []

theorem verified (ok : verifyChild c x text = some result) : Verified c x text := by
  obtain ⟨ts,scan,inner⟩ := unpack ok
  obtain ⟨tail,read,inner⟩ := unpack inner
  cases tail <;> cases inner
  obtain ⟨safe,workerTokens⟩ := AtomicAgent.worker_scanned scan
  exact ⟨safe,ts,workerTokens,read⟩

end JsProof.Test262.AtomicRetry
