import Test262AtomicTimeoutClient

/-!
The child template has no loop variable and expands to the same text on every iteration. The closing semicolon is optional only at worker EOF. Every timeout insertion is justified by exact Number rendering.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicTimeout
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (admit resume2023 syncTail2025 notified timed)
open AtomicBatch (held called)

open AtomicBatch (Pattern Part loop codeAt bindNat)
open AtomicAgent (host)
open AsyncFromSync (take tight textToken)
open AsyncAtomicPair (annotation)

def lex := AtomicBatch.lex

def Kind.many : Kind → Bool
  | .negative | .nan => false
  | _ => true

def field (many : Bool) : Read Part
  | ⟨.word "RUNNING",_⟩::t => some (.natural 1,t)
  | ⟨.word "WAIT_INDEX",_⟩::t => if many then some (.natural 0,t) else none
  | ⟨.word "TIMEOUT",_⟩::t => some (.text (ascii "1000"),t)
  | _ => none

theorem timeout_rendered (many : Bool) (line : Bool) (t : Tokens) :
    ∃ a, field many (⟨.word "TIMEOUT",line⟩::t) = some (.text a,t) ∧
      NumberText.render (.ofNat 1000) = some a :=
  ⟨_,rfl,clamp_long.2⟩

def worker (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.lp,.word "sab",.rp,.lc] (← host "receiveBroadcast" ts)
  let t ← take [.word "const",.word "i32a",.eq,.word "new",.word "Int32Array",
    .lp,.word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word "i32a",.comma,
    .number 1,.comma,.number 1,.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "wait",.lp,.word "i32a",.comma,
    .number 0,.comma,.number 0,.comma,.number 1000,.rp,.rp,.semi] (← host "report" t)
  let t ← take [.rp,.semi,.rc,.rp] (← host "leaving" t)
  if t.isEmpty then pure [] else take [.semi] t

def child (pat : Pattern) : Option Text := do
  let s ← AtomicBatch.fill 0 pat
  let ts ← AtomicAgent.scanWorker s
  let [] ← worker ts | none
  pure s

def Generated (pat : Pattern) (s : Text) :=
  AtomicBatch.Expanded 0 pat s ∧ (∀ u ∈ s, u < 128) ∧
    ∃ ts, Numeral.Scanner.Stream.Scanned AtomicAgent.part false (s.map Char.ofNat) ts ∧
      worker ts = some []

theorem generated (ok : child pat = some s) : Generated pat s := by
  obtain ⟨_,fill,ok⟩ := unpack ok
  obtain ⟨ts,scan,ok⟩ := unpack ok
  obtain ⟨tail,run,ok⟩ := unpack ok
  cases tail <;> cases ok
  exact ⟨AtomicBatch.expanded fill,(AtomicAgent.worker_scanned scan).1,
    ts,(AtomicAgent.worker_scanned scan).2,run⟩

def setup (many : Bool) (n : Nat) (t : Tokens) : Option Tokens := do
  let u ← if many then bindNat "WAIT_INDEX" 0 t else pure t
  let v ← bindNat "RUNNING" 1 u
  let w ← if many then do
    let a ← bindNat "NOTIFYCOUNT" n v
    let b ← bindNat "NUMAGENT" 3 a
    bindNat "BUFFER_SIZE" 4 b
  else pure v
  let x ← take [.word "const",.word "TIMEOUT",.eq,.word "$262",.dot,
    .word "agent",.dot,.word "timeouts",.dot,.word "long",.semi] w
  if many then loop x else pure x

def launch (many : Bool) (t : Tokens) : Option (Text × Tokens) := do
  let (pat,u) ← codeAt (field many) 12 true (← host "start" t)
  let rest ← take (if many then [.rp,.semi,.rc] else [.rp,.semi]) u
  let s ← child pat
  pure (s,rest)

def Started (many : Bool) (t : Tokens) (s : Text) (rest : Tokens) :=
  ∃ a pat b, host "start" t = some a ∧
    AtomicBatch.Parsed (field many) true a pat b ∧
    take (if many then [.rp,.semi,.rc] else [.rp,.semi]) b = some rest ∧ Generated pat s

theorem started {rest : Tokens} (ok : launch many t = some (s,rest)) : Started many t s rest := by
  obtain ⟨a,call,ok⟩ := unpack ok
  obtain ⟨⟨pat,b⟩,parts,ok⟩ := unpack ok
  obtain ⟨_,tail,ok⟩ := unpack ok
  obtain ⟨_,kid,ok⟩ := unpack ok
  cases ok
  exact ⟨a,pat,b,call,AtomicBatch.parsed parts,tail,generated kid⟩

end JsProof.Test262.AtomicTimeout
