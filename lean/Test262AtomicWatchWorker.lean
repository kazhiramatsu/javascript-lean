import Test262AtomicWatchLayout

/-!
Verify and expand each worker source. The B worker checks an atomic load against the matching numeric type after reporting the wait result. The number of B messages follows from that ordering.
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

def lex := AtomicBatch.lex

def field : Read Part
  | ⟨.word "RUNNING",_⟩::t => some (.natural 2,t)
  | ⟨.word "WAIT_INDEX",_⟩::t => some (.natural 0,t)
  | ⟨.word "WAIT_FAKE",_⟩::t => some (.natural 1,t)
  | ⟨.word "NOTIFY_INDEX",_⟩::t => some (.natural 3,t)
  | ⟨.word "TIMEOUT",_⟩::t => some (.text (ascii "1000"),t)
  | _ => none

theorem timeout_rendered (line : Bool) (t : Tokens) :
    ∃ a, field (⟨.word "TIMEOUT",line⟩::t) = some (.text a,t) ∧
      NumberText.render (.ofNat 1000) = some a :=
  ⟨_,rfl,AtomicTimeout.clamp_long.2⟩

def part (line : Bool) (c : Char) (cs : Runtime.Input) : Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '?','?'::_ | '?','.'::_ => none
  | '?',_ => some (.symbol (.word "?"),cs)
  | _,_ => AtomicAgent.part line c cs

def scan (s : Text) : Option Tokens := do
  guard (s.all fun u => u < 128)
  Numeral.Scanner.Stream.scan part (s.length+1) false (s.map Char.ofNat)

def Scanned (text : Text) (ts : Tokens) :=
  (∀ u ∈ text, u < 128) ∧
  Numeral.Scanner.Stream.Scanned part false (text.map Char.ofNat) ts

theorem scanned (ok : scan s = some ts) : Scanned s ts := by
  obtain ⟨_,valid,run⟩ := unpack ok
  exact ⟨fun u mem => of_decide_eq_true ((Values.checked_all _ _).mp
    (GeneratorMeta.guarded valid) u mem),Numeral.Scanner.Stream.sound run⟩

def markRead (v : View) (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "result",.eq,.word "Atomics",.dot,.word "load",
    .lp,.word v.name,.comma,.number 3,.rp,.same,v.literal 1,
    .word "?",.str (ascii "timeout after Atomics.notify"),.colon,
    .str (ascii "timeout before Atomics.notify"),.semi] t
  take [.str (ascii "W "),.plus,.word "result",.rp,.semi] (← host "report" t)

def worker (v : View) (b : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.lp,.word "sab",.rp,.lc] (← host "receiveBroadcast" ts)
  let t ← take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,
    .lp,.word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,
    .number 2,.comma,v.literal 1,.rp,.semi] t
  let t ← take [.str (ascii (if b then "B " else "A ")),.plus,
    .word "Atomics",.dot,.word "wait",.lp,.word v.name,.comma,
    .number (if b then 1 else 0),.comma,v.literal 0] (← host "report" t)
  let u ← if b then take [.comma,.number 1000] t else pure t
  let u ← take [.rp,.rp,.semi] u
  let w ← if b then markRead v u else pure u
  take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" w)

def child (v : View) (b : Bool) (pat : Pattern) : Option Text := do
  let s ← AtomicBatch.fill 0 pat
  let ts ← scan s
  let [] ← worker v b ts | none
  pure s

def Generated (v : View) (b : Bool) (pat : Pattern) (s : Text) :=
  AtomicBatch.Expanded 0 pat s ∧ ∃ ts, Scanned s ts ∧ worker v b ts = some []

theorem generated (ok : child v b pat = some s) : Generated v b pat s := by
  obtain ⟨_,fill,ok⟩ := unpack ok
  obtain ⟨ts,scan,ok⟩ := unpack ok
  obtain ⟨tail,run,ok⟩ := unpack ok
  cases tail <;> cases ok
  exact ⟨AtomicBatch.expanded fill,ts,scanned scan,run⟩

def launch (v : View) (b : Bool) : Read Text := fun t => do
  let (pat,u) ← codeAt field 12 true (← host "start" t)
  let tail ← take (if b then [.rp,.semi] else [.rp,.semi,.rc]) u
  let s ← child v b pat
  pure (s,tail)

def Started (v : View) (other : Bool) (t : Tokens) (s : Text) (rest : Tokens) :=
  ∃ a pat b, host "start" t = some a ∧ AtomicBatch.Parsed field true a pat b ∧
    take (if other then [.rp,.semi] else [.rp,.semi,.rc]) b = some rest ∧ Generated v other pat s

theorem started (ok : launch v b t = some (s,rest)) : Started v b t s rest := by
  obtain ⟨a,call,ok⟩ := unpack ok
  obtain ⟨⟨pat,u⟩,parts,ok⟩ := unpack ok
  obtain ⟨_,tail,ok⟩ := unpack ok
  obtain ⟨_,kid,ok⟩ := unpack ok
  cases ok
  exact ⟨a,pat,u,call,AtomicBatch.parsed parts,tail,generated kid⟩

end JsProof.Test262.AtomicWatch
