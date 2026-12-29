import Test262AtomicSuspendDirect

/-!
The checked parent may generate exactly one worker in a second realm. Preserve the RUNNING substitution, var or const local view, status bindings, report order and shutdown. Both token streams must be exhausted.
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

def assign (v : View) (name : String) : Read Arg := fun t => do
  let (a,t) ← call v (← take [.word "const",.word name,.eq] t)
  pure (a,← take [.semi] t)

def send (name : String) (t : Tokens) : Option Tokens := do
  take [.word name,.rp,.semi] (← host "report" t)

def sequence (v : View) : Read (List Arg) := fun t => do
  match t with
  | ⟨.word "const",_⟩::_ =>
    let (x,t) ← assign v "status1" t
    let (y,t) ← assign v "status2" t
    let (z,t) ← assign v "status3" t
    let t ← send "status1" t
    let t ← send "status2" t
    pure ([x,y,z],← send "status3" t)
  | _ =>
    let (x,t) ← call v (← host "report" t)
    pure ([x],← take [.rp,.semi] t)

def receive (v : View) : Read Body := fun ts => do
  let (env,t) ← declarations ts
  let t ← take [.word "function",.lp,.word "sab",.rp,.lc] (← host "receiveBroadcast" t)
  let ⟨.word decl,_⟩::t := t | none
  guard (decl = "var" ∨ decl = "const")
  let t ← take [.word v.name,.eq,.word "new",.word v.ctor,.lp,.word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number 1,
    .comma,v.literal 1,.rp,.semi] t
  let (xs,t) ← sequence v t
  pure (⟨env,xs⟩,← take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t))

def child (v : View) (text : Text) : Option Body := do
  let ts ← AtomicAgent.scanWorker text
  let (body,[]) ← receive v ts | none
  pure body

theorem child_read (ok : child v text = some body) :
    ∃ ts, (∀ u ∈ text, u < 128) ∧
    Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
    receive v ts = some (body,[]) := by
  obtain ⟨ts,scan,step⟩ := unpack ok
  obtain ⟨⟨b,tail⟩,read,step⟩ := unpack step
  obtain ⟨safe,tokens⟩ := AtomicAgent.worker_scanned scan
  cases tail <;> cases step
  exact ⟨ts,safe,tokens,read⟩

def startup : Read (Option View) := fun t => do
  let (prior,t) ← match t with
    | ⟨.word "const",_⟩::⟨.word "RUNNING",_⟩::_ => some (none,t)
    | _ => do
      let (v,t) ← makeView t
      pure (some v,t)
  let t ← take [.word "const",.word "RUNNING",.eq,.number 1,.semi] t
  pure (prior,← host "start" t)

def continuation (v : View) (b : Body) : Read Program := fun ts => do
  let (true,t) ← AtomicAgent.broadcast v ts | none
  let (xs,t) ← AtomicAgent.readChecks .plain (t.length+1) t
  let (some n,t) ← AtomicAgent.notice v t | none
  pure (⟨v,b,xs,some n⟩,t)

theorem linked (ok : continuation v body ts = some (p,t)) : p.view = v ∧ p.body = body := by
  obtain ⟨⟨flag,_⟩,_,ok⟩ := unpack ok
  cases flag with
  | false => cases ok
  | true =>
    obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
    obtain ⟨⟨n,_⟩,_,ok⟩ := unpack ok
    cases n <;> cases ok
    exact ⟨rfl,rfl⟩

def readWorker : Read Program := fun ts => do
  let (prior,ts) ← startup ts
  let (text,ts) ← AtomicAgent.expand .plain (ts.length+1) true ts
  let (view,ts) ← AtomicAgent.afterStart prior ts
  let body ← child view text
  continuation view body ts

def readProgram (worker : Bool) : Read Program :=
  if worker then readWorker else readDirect

def parse (worker : Bool) (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram worker ts | none
  pure p

theorem consumed (ok : parse worker ts = some p) : readProgram worker ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

def Spawned (tokens : Tokens) (p : Program) (text : Text) :=
  ∃ prior beginAt endAt rest ts, startup tokens = some (prior,beginAt) ∧
    AtomicAgent.Expanded .plain true beginAt text endAt ∧
    AtomicAgent.afterStart prior endAt = some (p.view,rest) ∧
    (∀ u ∈ text, u < 128) ∧
    Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
    receive p.view ts = some (p.body,[]) ∧
    continuation p.view p.body rest = some (p,[])

theorem generated (ok : parse true tokens = some p) : ∃ text, Spawned tokens p text := by
  have whole : readWorker tokens = some (p,[]) := consumed ok
  obtain ⟨⟨prior,a⟩,outer,more⟩ := unpack whole
  obtain ⟨⟨text,b⟩,build,more⟩ := unpack more
  obtain ⟨⟨view,c⟩,next,more⟩ := unpack more
  obtain ⟨body,inner,done⟩ := unpack more
  obtain ⟨rfl,rfl⟩ := linked done
  obtain ⟨ts,safe,scan,childBody⟩ := child_read inner
  exact ⟨text,prior,a,b,c,ts,outer,AtomicAgent.expanded build,next,safe,scan,childBody,done⟩

end JsProof.Test262.AtomicSuspend
