import Test262AtomicRetryWorker

/-!
One idle announcement, two identical workers in a bounded for loop, or two separately supplied workers. Only declared substitutions are in scope. The parent never relies on a delay as registration evidence.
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

open AtomicAgent (host)
open AsyncFromSync (take tight)

def buffer (v : View) (width : Nat) :=
  take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,.word "new",
    .word "SharedArrayBuffer",.lp,.word v.ctor,.dot,.word "BYTES_PER_ELEMENT",
    .star,.number width,.rp,.rp,.semi]

def setup : Client → Tokens → Option Tokens
  | .idle,t =>
    take [.word "const",.word "RUNNING",.eq,.number 0,.semi] t
  | .pair .shared,t => do
    let t ← take [.word "var",.word "WAIT_INDEX",.eq,.number 0,.semi,
      .word "var",.word "RUNNING",.eq,.number 1,.semi,
      .word "var",.word "NUMAGENT",.eq,.number 2,.semi] t
    let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,
      .word "i",.word "<",.word "NUMAGENT",.semi,.word "i"] t
    take [.increment,.rp,.lc] (← tight t)
  | .pair (.split v),t => do
    let t ← take [.word "var",.word "NUMAGENT",.eq,.number 2,.semi,
      .word "var",.word "RUNNING",.eq,.number 4,.semi] t
    if v.layout.big then buffer v 5 t else pure t

def start (c : Client) (x : Agent) (t : Tokens) : Option Tokens := do
  let (code,t) ← expand c 12 true (← host "start" t)
  let _ ← verifyChild c x code
  take [.rp,.semi] t

def Started (c : Client) (x : Agent) (t rest : Tokens) (code : Text) :=
  ∃ a b, host "start" t = some a ∧ Expanded c true a code b ∧
    Verified c x code ∧ take [.rp,.semi] b = some rest

theorem started (ok : start c x t = some rest) :
    ∃ code, Started c x t rest code := by
  obtain ⟨a,invoked,ok⟩ := unpack ok
  obtain ⟨⟨code,b⟩,sub,ok⟩ := unpack ok
  obtain ⟨_,checked,done⟩ := unpack ok
  exact ⟨code,a,b,invoked,expanded sub,verified checked,done⟩

def workers : Client → Tokens → Option Tokens
  | .idle,t => start .idle .a t
  | .pair .shared,t => do
    let t ← start (.pair .shared) .a t
    take [.rc] t
  | .pair (.split v),t => do
    let t ← start (.pair (.split v)) .a t
    start (.pair (.split v)) .b t

inductive Children : Client → Tokens → Tokens → List Text → Prop where
  | idle : Started .idle .a t u text → Children .idle t u [text]
  | twice : Started (.pair .shared) .a t u text → Verified (.pair .shared) .b text →
      take [.rc] u = some rest → Children (.pair .shared) t rest [text,text]
  | split : Started (.pair (.split v)) .a t u first →
      Started (.pair (.split v)) .b u rest second →
      Children (.pair (.split v)) t rest [first,second]

theorem Children.size (ok : Children c t rest codes) : codes.length = c.agents := by
  cases ok <;> rfl

theorem generated (ok : workers c t = some rest) :
    ∃ codes, Children c t rest codes := by
  cases c with
  | idle =>
    obtain ⟨text,start⟩ := started (c := .idle) (x := .a) (t := t) ok
    exact ⟨_,.idle start⟩
  | pair m =>
    cases m with
    | shared =>
      rw [workers] at ok
      obtain ⟨u,first,done⟩ := unpack ok
      obtain ⟨text,head⟩ := started first
      have valid : Verified (.pair .shared) .b text := by
        obtain ⟨_,_,_,_,valid,_⟩ := head
        exact valid
      exact ⟨_,.twice head valid done⟩
    | split v =>
      rw [workers] at ok
      obtain ⟨u,first,second⟩ := unpack ok
      obtain ⟨text,one⟩ := started first
      obtain ⟨other,two⟩ := started second
      exact ⟨_,.split one two⟩

def broadcast (c : Client) (t : Tokens) : Option Tokens := do
  let v := c.view
  let t ← if v.layout.big then some t else buffer v c.width t
  let t ← take [.word v.name,.rp,.semi] (← host "safeBroadcast" t)
  let t ← take [.word v.name,.comma,.word "RUNNING",.comma] (← host "waitUntil" t)
  let t ← match c with
    | .idle => take [.number 1] t
    | .pair _ => AsyncAtomicPair.count v t
  let t ← take [.rp,.semi] t
  match c with
  | .pair .shared => take [.rp,.semi] (← host "tryYield" t)
  | _ => pure t

end JsProof.Test262.AtomicRetry
