import Test262AtomicWatchWorker
import Test262AtomicWatchRun

/-!
Require the marker store after the notification assertion, then five pushes, one default sort, and the entire indexed assertion sequence. BigInt waitUntil must convert the full four-agent sum.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros Span)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (resume2023 notified timed)
open AtomicBatch (held called)
open AtomicRetry (Ready Weave Joint Clear fresh)
open AtomicCell (Record Serial)
open AtomicImmediate (inspected)
open AtomicBatch (Pattern Part loop codeAt bindNat)
open AtomicAgent (host)
open AsyncFromSync (take tight textToken)
open AsyncAtomicPair (annotation)

def setup (t : Tokens) : Option Tokens := do
  let t ← bindNat "WAIT_INDEX" 0 t
  let t ← bindNat "WAIT_FAKE" 1 t
  let t ← bindNat "RUNNING" 2 t
  let t ← bindNat "NOTIFY_INDEX" 3 t
  let t ← bindNat "NUMAGENT" 3 t
  let t ← bindNat "TIMEOUT_AGENT_MESSAGES" 2 t
  let t ← bindNat "BUFFER_SIZE" 4 t
  take [.word "const",.word "TIMEOUT",.eq,.word "$262",.dot,
    .word "agent",.dot,.word "timeouts",.dot,.word "long",.semi] t

def allocation (v : View) :=
  take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,
      .word "new",.word "SharedArrayBuffer",.lp,.word v.ctor,.dot,
      .word "BYTES_PER_ELEMENT",.star,.word "BUFFER_SIZE",.rp,.rp,.semi]

def identify : Read Bool
  | ⟨.word "const",line⟩::ts => do
    let u ← allocation .words (⟨.word "const",line⟩::ts)
    pure (true,← loop u)
  | t => do pure (false,← loop t)

def goal : Bool → List Lexeme
  | false => [.word "NUMAGENT",.plus,.number 1]
  | true => [.word "BigInt",.lp,.word "NUMAGENT",.plus,.number 1,.rp]

def broadcast (big : Bool) (t : Tokens) : Option Tokens := do
  let v := view big
  let u ← if big then pure t else allocation v t
  let t ← take [.word v.name,.rp,.semi] (← host "safeBroadcast" u)
  let t ← take ([.word v.name,.comma,.word "RUNNING",.comma] ++ goal big ++ [.rp,.semi])
    (← host "waitUntil" t)
  let t ← take [.rp,.semi] (← host "tryYield" t)
  let t ← take [.word "Atomics",.dot,.word "notify",.lp,.word v.name,.comma,
    .word "WAIT_INDEX",.rp,.comma,.word "NUMAGENT"] (← AtomicImmediate.same t)
  take [.word "Atomics",.dot,.word "store",.lp,.word v.name,.comma,
    .word "NOTIFY_INDEX",.comma,v.literal 1,.rp,.semi] (← annotation t)

def collect (t : Tokens) : Option Tokens := do
  let u ← take [.word "const",.word "reports",.eq,.lb,.rb,.semi,
    .word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",
    .word "<",.word "NUMAGENT",.plus,.word "TIMEOUT_AGENT_MESSAGES",.semi,.word "i"] t
  let v ← take [.increment,.rp,.lc,.word "reports",.dot,.word "push",.lp] (← tight u)
  take [.rp,.rp,.semi,.rc,.word "reports",.dot,.word "sort",.lp,.rp,.semi] (← host "getReport" v)

def assertion (key : List Lexeme) : Read Text := fun t => do
  let a ← take ([.word "reports",.lb] ++ key ++ [.rb,.comma]) (← AtomicImmediate.same t)
  let (s,tail) ← textToken a
  pure (s,← annotation tail)

def checks : Read (List Text) := fun t => do
  let (a,u) ← assertion [.word "i"] (← loop t)
  let (b,v) ← assertion [.word "NUMAGENT"] (← take [.rc] u)
  let (w,tail) ← assertion [.word "NUMAGENT",.plus,.number 1] v
  pure ([a,a,a,b,w],tail)

def parse (t : Tokens) : Option Program := do
  let (big,u) ← identify (← setup t)
  let (_,v) ← launch (view big) false u
  let (_,w) ← launch (view big) true v
  let mail ← collect (← broadcast big w)
  let (items,[]) ← checks mail | none
  pure ⟨big,items⟩

def Spawned (t : Tokens) (f : Program) (a b : Text) :=
  ∃ h u v w r mail, setup t = some h ∧ identify h = some (f.big,u) ∧
    Started (view f.big) false u a v ∧ Started (view f.big) true v b w ∧
    broadcast f.big w = some r ∧ collect r = some mail ∧ checks mail = some (f.expected,[])

theorem consumed (ok : parse t = some f) : ∃ a b, Spawned t f a b := by
  obtain ⟨h,decls,ok⟩ := unpack ok
  obtain ⟨⟨_,u⟩,form,ok⟩ := unpack ok
  obtain ⟨⟨a,v⟩,first,ok⟩ := unpack ok
  obtain ⟨⟨b,w⟩,second,ok⟩ := unpack ok
  obtain ⟨r,broad,ok⟩ := unpack ok
  obtain ⟨mail,reads,ok⟩ := unpack ok
  obtain ⟨⟨_,left⟩,compared,ok⟩ := unpack ok
  cases left <;> cases ok
  exact ⟨a,b,h,u,v,w,r,mail,decls,form,started first,started second,broad,reads,compared⟩

end JsProof.Test262.AtomicWatch
