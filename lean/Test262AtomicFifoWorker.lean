import Test262AtomicFifoLayout

/-!
Expand each worker at its own loop index. The lock clients copy the current index to agentNum before substitution. The exact order of report, wait, optional status report and final ID report is checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicFifo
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


open AtomicBatch (held called park)
open AtomicNotify (State notify)

open AtomicAgent (host)
open AtomicBatch (Part Pattern codeAt Parsed scan Scanned Expanded fill)
open AsyncFromSync (take)

def field (k : Kind) : Read Part
  | ⟨.word "WAIT_INDEX",_⟩::t => some (.natural 0,t)
  | ⟨.word "RUNNING",_⟩::t => some (.natural k.counter,t)
  | t =>
    match k,t with
    | .spin,⟨.word "SPIN",_⟩::⟨.plus,_⟩::⟨.word "i",_⟩::rest => some (.index 1,rest)
    | .spin,⟨.word "i",_⟩::rest => some (.index 0,rest)
    | .lock _,⟨.word "LOCK_INDEX",_⟩::rest => some (.natural 2,rest)
    | .lock _,⟨.word "agentNum",_⟩::rest => some (.index 0,rest)
    | _,_ => none

def report (arg : Lexeme) (t : Tokens) : Option Tokens := do
  take [arg,.rp,.semi] (← host "report" t)

def acquire (k : Kind) (i : Nat) (t : Tokens) : Option Tokens :=
  let v := k.view
  let base := [.word "while",.lp,.word "Atomics",.dot]
  match k with
  | .spin =>
    take (base ++ [.word "load",.lp,.word v.name,.comma,.number (k.gate i),.rp,
      .same,.number 0,.rp,.lc,.rc]) t
  | .lock _ =>
    take (base ++ [.word "compareExchange",.lp,.word v.name,.comma,.number (k.gate i),
      .comma,v.literal 0,.comma,v.literal 1,.rp,.word "!==",v.literal 0,.rp,.semi]) t

def worker (k : Kind) (i : Nat) (t : Tokens) : Option Tokens := do
  let v := k.view
  let t ← take [.word "function",.lp,.word "sab",.rp,.lc] (← host "receiveBroadcast" t)
  let t ← take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,.word "sab",.rp,
    .semi,.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number k.counter,
    .comma,v.literal 1,.rp,.semi] t
  let t ← report (.number i) (← acquire k i t)
  let t ← if k = .spin then some t else take [.word "var",.word "status",.eq] t
  let t ← take [.word "Atomics",.dot,.word "wait",.lp,.word v.name,.comma,
      .number 0,.comma,v.literal 0,.rp,.semi] t
  let t ← if k = .spin then some t else report (.word "status") t
  let t ← report (.number i) t
  take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t)

def accepted (k : Kind) (i : Nat) (pat : Pattern) : Option Unit := do
  let text ← fill i pat
  let ts ← scan text
  let [] ← worker k i ts | none
  pure ()

def Generated (k : Kind) (i : Nat) (pat : Pattern) :=
  ∃ text ts, Expanded i pat text ∧ Scanned text ts ∧ worker k i ts = some []

theorem generated (ok : (accepted k i pat).isSome = true) : Generated k i pat := by
  have done : accepted k i pat = some () := by
    cases found : accepted k i pat with
    | none => rw [found] at ok; cases ok
    | some u => cases u; rfl
  obtain ⟨text,render,ok⟩ := unpack done
  obtain ⟨ts,tokenized,ok⟩ := unpack ok
  obtain ⟨rest,read,ok⟩ := unpack ok
  cases rest <;> cases ok
  exact ⟨text,ts,AtomicBatch.expanded render,AtomicBatch.scanned tokenized,read⟩

def start (k : Kind) (t : Tokens) : Option Tokens := do
  let (pat,tail) ← codeAt (field k) 12 true (← host "start" t)
  guard (agents.all fun i => (accepted k i pat).isSome)
  take [.rp,.semi,.rc] tail

def Started (k : Kind) (t rest : Tokens) :=
  ∃ u w pat, host "start" t = some u ∧ Parsed (field k) true u pat w ∧
    (∀ i ∈ agents, Generated k i pat) ∧ take [.rp,.semi,.rc] w = some rest

theorem started (ok : start k t = some rest) : Started k t rest := by
  obtain ⟨u,called,ok⟩ := unpack ok
  obtain ⟨⟨pat,w⟩,source,ok⟩ := unpack ok
  obtain ⟨_,all,ok⟩ := unpack ok
  exact ⟨u,w,pat,called,AtomicBatch.parsed source,fun i m =>
    generated ((Values.checked_all _ _).mp (GeneratorMeta.guarded all) i m),ok⟩

end JsProof.Test262.AtomicFifo
