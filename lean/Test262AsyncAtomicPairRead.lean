import Test262AsyncAtomicPairRun

/-!
Expand both complete worker templates under the sole supported interpolation RUNNING. Name resolution, element widths, counter conversion, helper and assertion ordering and the matching timeout or index forms are checked before evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPair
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
open AsyncAtomicRace (Clock Serviced Polling Repeated First applySchedule clear pending sent notify Cut)

open AsyncFromSync (take tight textToken)
open AtomicAgent (host expand)
def lex := AtomicAgent.lex

def startup (ts : Tokens) : Option Tokens := do
  let (true,t) ← AtomicWaitGate.announce ts | none
  let t ← take [.word "const",.word "WAIT_INDEX",.eq,.number 0,.semi] t
  let t ← take [.word "const",.word "RUNNING",.eq,.number 1,.semi] t
  let t ← take [.word "const",.word "NUMAGENT",.eq,.number 2,.semi] t
  host "start" (← take [.word "const",.word "NOTIFYCOUNT",.eq,.number 2,.semi] t)

def again (ts : Tokens) : Option Tokens := do
  host "start" (← take [.rp,.semi] ts)

def args (v : View) (x : Agent) : Read Form
  | ⟨.word "undefined",_⟩::t => do
    pure (.index,← take [.comma,v.literal 0] t)
  | ⟨.number 0,_⟩::t => do
    let t ← take [.comma,v.literal 0] t
    let t ← if x = .a then take [.comma,.word "undefined"] t else some t
    pure (.timeout,t)
  | _ => none

def worker (v : View) (x : Agent) : Read Form := fun t => do
  let t ← take [.word "async"] (← host "receiveBroadcast" t)
  let t ← take [.lp,.word "sab",.rp] (← tight t)
  let t ← take [.arrow,.lc] (← tight t)
  let t ← take [.word "var",.word v.name,.eq,.word "new",.word v.ctor,.lp,
    .word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number 1,
    .comma,v.literal 1,.rp,.semi] t
  let t ← take [.str x.label,.plus,.lp,.word "await",.word "Atomics",.dot,.word "waitAsync",
    .lp,.word v.name,.comma] (← host "report" t)
  let (form,t) ← args v x t
  let t ← take [.rp,.dot,.word "value",.rp,.rp,.semi] t
  pure (form,← take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t))

def verify (v : View) (x : Agent) (text : Text) : Option Form := do
  let ts ← AtomicAgent.scanWorker text
  let (f,[]) ← worker v x ts | none
  pure f

def Verified (v : View) (x : Agent) (text : Text) (f : Form) :=
  (∀ u ∈ text, u < 128) ∧ ∃ ts,
    Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
    worker v x ts = some (f,[])

theorem verified (ok : verify v x text = some f) : Verified v x text f := by
  obtain ⟨ts,scan,inner⟩ := unpack ok
  obtain ⟨⟨form,tail⟩,read,inner⟩ := unpack inner
  cases tail <;> cases inner
  obtain ⟨safe,workerTokens⟩ := AtomicAgent.worker_scanned scan
  exact ⟨safe,ts,workerTokens,read⟩

def count (v : View) :=
  take (if v.layout.big then
    [.word "BigInt",.lp,.word "NUMAGENT",.rp] else [.word "NUMAGENT"])

def annotation (t : Tokens) : Option Tokens := do
  let (_,t) ← textToken (← take [.comma] t)
  take [.rp,.semi] t

def parent (v : View) (ts : Tokens) : Option Tokens := do
  let t ← take [.word v.name,.comma,.word "RUNNING",.comma] (← host "safeBroadcastAsync" ts)
  let t ← take [.rp,.dot,.word "then",.lp,.word "async"] (← count v t)
  let t ← take [.lp,.word "agentCount",.rp] (← tight t)
  let t ← take [.arrow,.lc] (← tight t)
  let t ← take [.word "agentCount",.comma] (← AtomicImmediate.same t)
  let t ← annotation (← count v t)
  let t ← take [.word "Atomics",.dot,.word "notify",.lp,.word v.name,
    .comma,.word "WAIT_INDEX",.comma,.word "NOTIFYCOUNT",.rp,
    .comma,.word "NOTIFYCOUNT"] (← AtomicImmediate.same t)
  annotation t

def getReport (t : Tokens) : Option Tokens := do
  take [.rp,.comma] (← host "getReportAsync" (← take [.word "await"] t))

def assertion (index : Nat) : Read Text := fun t => do
  let t ← take [.word "reports",.lb,.number index,.rb,.comma] (← AtomicImmediate.same t)
  let (s,t) ← textToken t
  pure (s,← annotation t)

def continuation (v : View) (f : Form) : Read Program := fun ts => do
  let t ← take [.word "const",.word "reports",.eq,.lb] (← parent v ts)
  let t ← take [.rb,.semi] (← getReport (← getReport t))
  let t ← take [.word "reports",.dot,.word "sort",.lp,.rp,.semi] t
  let (left,t) ← assertion 0 t
  let (right,t) ← assertion 1 t
  let t ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
  pure (⟨v,f,[left,right]⟩,t)

theorem linked (ok : continuation v f ts = some (p,t)) : p.view = v ∧ p.form = f := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  cases ok
  exact ⟨rfl,rfl⟩

def readProgram : Read Program := fun ts => do
  let t ← startup ts
  let (left,t) ← expand .plain (t.length+1) true t
  let t ← again t
  let (right,t) ← expand .plain (t.length+1) true t
  let (v,t) ← AtomicAgent.afterStart none t
  let f ← verify v .a left
  let g ← verify v .b right
  if v ≠ .short ∧ f = g then continuation v f t else none

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

def Spawned (tokens : Tokens) (p : Program) (left right : Text) :=
  ∃ a b c d e, startup tokens = some a ∧ AtomicAgent.Expanded .plain true a left b ∧
    again b = some c ∧ AtomicAgent.Expanded .plain true c right d ∧
    AtomicAgent.afterStart none d = some (p.view,e) ∧ p.view ≠ .short ∧
    Verified p.view .a left p.form ∧ Verified p.view .b right p.form ∧
    continuation p.view p.form e = some (p,[])

theorem generated (ok : parse tokens = some p) : ∃ left right, Spawned tokens p left right := by
  obtain ⟨a,start,more⟩ := unpack (consumed ok)
  obtain ⟨⟨left,b⟩,one,more⟩ := unpack more
  obtain ⟨c,other,more⟩ := unpack more
  obtain ⟨⟨right,d⟩,two,more⟩ := unpack more
  obtain ⟨⟨v,e⟩,last,more⟩ := unpack more
  obtain ⟨f,first,more⟩ := unpack more
  obtain ⟨g,second,done⟩ := unpack more
  split at done
  next valid =>
    obtain ⟨width,rfl⟩ := valid
    obtain ⟨view,form⟩ := linked done
    subst v f
    exact ⟨left,right,a,b,c,d,e,start,AtomicAgent.expanded one,other,AtomicAgent.expanded two,
      last,width,verified first,verified second,done⟩
  next => cases done

end JsProof.Test262.AsyncAtomicPair
