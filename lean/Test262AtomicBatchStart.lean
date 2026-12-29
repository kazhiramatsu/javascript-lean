import Test262AtomicBatchWorker
import Test262AsyncAtomicWokenLex

/-!
The parent Script launches one or two worker templates. Every loop iteration is expanded separately using the current index. The parser consumes every binding before accepting the worker schedule.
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
open AsyncFromSync (take tight)

def lex := AsyncAtomicWoken.lex

def hasUndefined : Tokens → Bool
  | [] => false
  | ⟨.word "undefined",_⟩::_ => true
  | _::t => hasUndefined t

def identify : Tokens → Option Kind
  | ⟨.word "const",_⟩::⟨.word "RUNNING",_⟩::_::⟨.number 0,_⟩::t =>
    some (.labels (hasUndefined t))
  | ⟨.word "const",_⟩::⟨.word "RUNNING",_⟩::_ => some (.nan false)
  | ⟨.word "const",_⟩::⟨.word "i64a",_⟩::_ => some (.nan true)
  | ⟨.word "const",_⟩::⟨.word "WAIT_INDEX",_⟩::t =>
    if (take [.eq,.number 0,.semi,.word "const",.word "RUNNING",.eq,.number 1,.semi,
          .word "const",.word "NUMAGENT",.eq,.number 2] t).isSome then some .mixed else some .common
  | _ => none

def bindNat (name : String) (n : Nat) :=
  take [.word "const",.word name,.eq,.number n,.semi]

def loop (t : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,
    .word "i",.word "<",.word "NUMAGENT",.semi,.word "i"] t
  take [.increment,.rp,.lc] (← tight t)

def setup (k : Kind) (t : Tokens) : Option Tokens := do
  match k with
  | .labels _ =>
    let t ← bindNat "RUNNING" k.running t
    let t ← bindNat "WAIT_INDEX" k.location t
    let t ← bindNat "BUFFER_SIZE" 2 t
    loop (← bindNat "NUMAGENT" k.agents.length t)
  | .common | .mixed =>
    let t ← bindNat "WAIT_INDEX" k.location t
    let t ← bindNat "RUNNING" k.running t
    let t ← bindNat "NUMAGENT" k.agents.length t
    if k = .mixed then bindNat "NOTIFYCOUNT" 2 t else loop (← bindNat "BUFFER_SIZE" 4 t)
  | .nan true =>
    bindNat "RUNNING" k.running (← AtomicRetry.buffer k.view 4 t)
  | .nan false => bindNat "RUNNING" k.running t

structure Scripts where
  first : Pattern
  second : Option Pattern

def Scripts.child (s : Scripts) (i : Nat) :=
  if i = 1 then s.second.getD s.first else s.first

def start (k : Kind) : Read Pattern := fun t => do
  let (pat,u) ← codeAt (field k) 12 true (← host "start" t)
  pure (pat,← take [.rp,.semi] u)

def Started (k : Kind) (t : Tokens) (pat : Pattern) (rest : Tokens) :=
  ∃ a b, host "start" t = some a ∧ Parsed (field k) true a pat b ∧ take [.rp,.semi] b = some rest

theorem started (ok : start k t = some (pat,rest)) : Started k t pat rest := by
  obtain ⟨a,call,ok⟩ := unpack ok
  obtain ⟨⟨_,b⟩,part,ok⟩ := unpack ok
  obtain ⟨_,tail,ok⟩ := unpack ok
  cases ok
  exact ⟨a,b,call,parsed part,tail⟩

def more : Kind → Read (Option Pattern)
  | .mixed,t => do
    let (pat,u) ← start .mixed t
    pure (some pat,u)
  | .nan _,t => some (none,t)
  | _,t => do pure (none,← take [.rc] t)

inductive More : Kind → Tokens → Option Pattern → Tokens → Prop where
  | another : Started .mixed t pat rest → More .mixed t (some pat) rest
  | one : More (.nan big) t none t
  | labels : take [.rc] t = some rest → More (.labels explicit) t none rest
  | common : take [.rc] t = some rest → More .common t none rest

theorem added (ok : more k t = some (pat,rest)) : More k t pat rest := by
  cases k with
  | mixed =>
    obtain ⟨⟨_,_⟩,call,ok⟩ := unpack ok
    cases ok
    exact .another (started call)
  | nan big => cases ok; exact .one
  | labels e =>
    obtain ⟨_,rc,ok⟩ := unpack ok
    cases ok
    exact .labels rc
  | common =>
    obtain ⟨_,rc,ok⟩ := unpack ok
    cases ok
    exact .common rc

def scripts (k : Kind) : Read Scripts := fun t => do
  let (a,u) ← start k t
  let (b,rest) ← more k u
  let s : Scripts := ⟨a,b⟩
  guard (k.agents.all fun i => accepted k i (s.child i))
  pure (s,rest)

structure Children (k : Kind) (t : Tokens) (s : Scripts) (rest : Tokens) : Prop where
  source : ∃ u, Started k t s.first u ∧ More k u s.second rest
  body : ∀ i ∈ k.agents, ∃ code, Generated k i (s.child i) code

theorem children (ok : scripts k t = some (s,rest)) : Children k t s rest := by
  obtain ⟨⟨a,u⟩,first,ok⟩ := unpack ok
  obtain ⟨⟨b,_⟩,second,ok⟩ := unpack ok
  obtain ⟨_,check,ok⟩ := unpack ok
  cases ok
  exact ⟨⟨u,started first,added second⟩,fun i h =>
    generated ((Values.checked_all _ _).mp (GeneratorMeta.guarded check) i h)⟩

end JsProof.Test262.AtomicBatch
