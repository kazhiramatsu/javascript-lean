import Test262AtomicFifoWorker
import Test262AtomicFifoWitness

/-!
Read the parent, the three generated children, every loop and all comparison operands. A malformed claim is retained as data until the semantic check.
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

open AsyncFromSync (take textToken)
open AtomicBatch (bindNat loop Pattern codeAt)
open AtomicImmediate (same)
open AtomicAgent (host)

def lex := AtomicBatch.lex

structure Program where
  kind : Kind
  storeClaim : Option Nat
  notifyClaim : Nat
  status : Option Text
  deriving Repr, DecidableEq, Lean.ToExpr

def identify : Tokens → Option Kind
  | ⟨.word "const",_⟩::_ => some .spin
  | ⟨.word "var",_⟩::⟨.word "NUMAGENT",_⟩::_ => some (.lock false)
  | ⟨.word "var",_⟩::⟨.word "WAIT_INDEX",_⟩::_ => some (.lock true)
  | _ => none

def countTag : List Lexeme := [.word "var",.word "NUMAGENT",.eq,.number 3,.semi]

def setup (k : Kind) (t : Tokens) : Option Tokens := do
  match k with
  | .spin =>
    let t ← bindNat "NUMAGENT" 3 t
    let t ← bindNat "WAIT_INDEX" 0 t
    let t ← bindNat "SPIN" 1 t
    loop (← take [.word "const",.word "RUNNING",.eq,.word "SPIN",.plus,.word "NUMAGENT",
      .semi,.word "const",.word "BUFFER_SIZE",.eq,.word "RUNNING",.plus,.number 1,.semi] t)
  | .lock big =>
    let t ← if big then some t else take countTag t
    let t ← take [.word "var",.word "WAIT_INDEX",.eq,.number 0,.semi,
      .word "var",.word "RUNNING",.eq,.number 1,.semi,.word "var",.word "LOCK_INDEX",
      .eq,.number 2,.semi] t
    let t ← if big then AtomicRetry.buffer k.view 4 (← take countTag t) else some t
    take [.word "var",.word "agentNum",.eq,.word "i",.semi] (← loop t)

def allocate : Kind → Tokens → Option Tokens
  | .lock true,t => some t
  | .lock false,t => AtomicRetry.buffer .cells 4 t
  | .spin,t => AtomicBatch.allocation .common t

def broadcast (k : Kind) (t : Tokens) : Option Tokens := do
  let v := k.view
  let t ← take [.word v.name,.rp,.semi] (← host "safeBroadcast" (← allocate k t))
  let t ← take [.word v.name,.comma,.word "RUNNING",.comma] (← host "waitUntil" t)
  let t ← if k = .lock true then take [.word "BigInt",.lp,.word "NUMAGENT",.rp] t
    else take [.word "NUMAGENT"] t
  take [.rp,.semi] t

def push (name : String) (t : Tokens) : Option Tokens := do
  let t ← host "getReport" (← take [.word name,.dot,.word "push",.lp] t)
  take [.rp,.rp,.semi] t

def array (decl name : String) (t : Tokens) : Option Tokens := do
  loop (← take [.word decl,.word name,.eq,.lb,.rb,.semi] t)

def yieldAfter (t : Tokens) : Option Tokens := do
  take [.rp,.semi] (← host "tryYield" t)

def signal (v : View) := take [.word "Atomics",.dot,.word "notify",.lp,.word v.name,
  .comma,.word "WAIT_INDEX",.comma,.number 1,.rp]

def claim : Read Nat
  | ⟨.comma,_⟩::⟨.number n,_⟩::⟨.comma,_⟩::t => some (n,t)
  | _ => none

def label (a b : String) (t : Tokens) : Option Tokens := do
  let (pat,t) ← codeAt (field .spin) 3 true t
  guard (pat = [.text (ascii a),.index 0,.text (ascii b)])
  take [.rp,.semi] t

def spin (t : Tokens) : Option (Program × Tokens) := do
  let t ← same (← array "var" "waiterlist" t)
  let t ← take [.word "Atomics",.dot,.word "store",.lp,.word "i32a",.comma,.word "SPIN",
    .plus,.word "i",.comma,.number 1,.rp] t
  let (s,t) ← claim t
  let t ← label "Atomics.store(i32a, SPIN + " ", 1) returns 1" t
  let t ← yieldAfter (← push "waiterlist" t)
  let t ← array "var" "notified" (← take [.rc] t)
  let (n,t) ← claim (← signal .cells (← same t))
  let t ← label "Atomics.notify(i32a, WAIT_INDEX, 1) returns 1 (" ")" t
  let t ← same (← take [.rc] (← push "notified" t))
  let t ← take [.word "notified",.dot,.word "join",.lp,.str [],.rp,.comma,
    .word "waiterlist",.dot,.word "join",.lp,.str [],.rp] t
  pure (⟨.spin,some s,n,none⟩,← AsyncAtomicPair.annotation t)

def message (endIndex : Bool) (t : Tokens) : Option Tokens := do
  let (_,t) ← textToken t
  let t ← take [.plus,.word "i"] t
  let t ← if endIndex then take [.plus,.str (ascii "]`")] t else some t
  take [.rp,.semi] t

def locks (big : Bool) (t : Tokens) : Option (Program × Tokens) := do
  let k := Kind.lock big
  let v := k.view
  let t ← host "waitUntil" (← array "const" "started" t)
  let t ← take [.word v.name,.comma,.word "LOCK_INDEX",.comma,v.literal 1,.rp,.semi] t
  let t ← yieldAfter (← push "started" t)
  let t ← take [.word "Atomics",.dot,.word "store",.lp,.word v.name,.comma,.word "LOCK_INDEX",
    .comma,v.literal 0,.rp,.semi,.rc] t
  let t ← take [.word "var",.word "woken",.eq,.number 0,.semi,.word "while",.lp,.lp,
    .word "woken",.eq] (← loop t)
  let t ← same (← take [.rp,.same,.number 0,.rp,.semi] (← signal v t))
  let (n,t) ← claim (← take [.word "woken"] t)
  let t ← host "getReport" (← same (← message false t))
  let (s,t) ← textToken (← take [.rp,.comma] t)
  let t ← host "getReport" (← same (← message false (← take [.comma] t)))
  let t ← take [.rp,.comma,.word "started",.lb,.word "i",.rb,.comma] t
  pure (⟨k,none,n,some s⟩,← take [.rc] (← message true t))

def body : Kind → Read Program
  | .spin => spin
  | .lock big => locks big

theorem linked (ok : body k t = some (p,rest)) : p.kind = k := by
  cases k with
  | spin =>
    unfold body spin at ok
    repeat obtain ⟨_,_,ok⟩ := unpack ok
    cases ok
    rfl
  | lock big =>
    unfold body locks at ok
    repeat obtain ⟨_,_,ok⟩ := unpack ok
    cases ok
    rfl

def parse (t : Tokens) : Option Program := do
  let k ← identify t
  let u ← setup k t
  let w ← start k u
  let rest ← broadcast k w
  let (p,[]) ← body k rest | none
  pure p

def Spawned (t : Tokens) (p : Program) :=
  ∃ u w rest, identify t = some p.kind ∧ setup p.kind t = some u ∧
    Started p.kind u w ∧ broadcast p.kind w = some rest ∧ body p.kind rest = some (p,[])

theorem consumed (ok : parse t = some p) : Spawned t p := by
  obtain ⟨k,chosen,ok⟩ := unpack ok
  obtain ⟨u,header,ok⟩ := unpack ok
  obtain ⟨w,kids,ok⟩ := unpack ok
  obtain ⟨rest,base,ok⟩ := unpack ok
  obtain ⟨⟨_,left⟩,bodyOk,ok⟩ := unpack ok
  cases left <;> cases ok
  refine ⟨u,w,rest,?_⟩
  rw [linked bodyOk]
  exact ⟨chosen,header,started kids,base,bodyOk⟩

end JsProof.Test262.AtomicFifo
