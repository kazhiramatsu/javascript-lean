import Test262AtomicBatchTemplate

/-!
All callback arguments, labels and timeout forms are checked after interpolation. An unknown identifier, an unconsumed suffix or an additional worker statement fails before scheduling.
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

open AsyncFromSync (take)
open AtomicAgent (host)
open JsProof.Test262.Runtime (Input)

/-- An isolated hexadecimal token for the code of capital A. Reject an
identifier, another digit or a BigInt suffix adjacent to the literal. -/
def token (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) :=
  match c,cs with
  | '0','x'::'4'::'1'::rest =>
    if rest.head?.any idPart then none else some (.symbol (.number 65),rest)
  | _,_ => AtomicAgent.part line c cs

def scan (s : Text) : Option Tokens := do
  guard (s.all fun u => u < 128)
  Numeral.Scanner.Stream.scan token (s.length+1) false (s.map Char.ofNat)

def Scanned (text : Text) (ts : Tokens) :=
  (∀ u ∈ text, u < 128) ∧
  Numeral.Scanner.Stream.Scanned token false (text.map Char.ofNat) ts

theorem scanned (ok : scan s = some ts) : Scanned s ts := by
  obtain ⟨_,valid,run⟩ := unpack ok
  exact ⟨fun u mem => of_decide_eq_true ((Values.checked_all _ _).mp
    (GeneratorMeta.guarded valid) u mem),Numeral.Scanner.Stream.sound run⟩

def delay : Kind → Nat → List Lexeme
  | .nan _,_ => [.comma,.word "NaN"]
  | .mixed,0 => [.comma,.word "undefined"]
  | _,_ => []

def wait (k : Kind) (i : Nat) (t : Tokens) : Option Tokens := do
  let v := k.view
  let t ← take [.word "Atomics",.dot,.word "wait",.lp,.word v.name,.comma,
    .number k.location,.comma,v.literal 0] t
  take [.rp] (← take (delay k i) t)

def statements (k : Kind) (i : Nat) (ts : Tokens) : Option Tokens := do
  match k with
  | .labels _ =>
    let t ← wait k i (← take [.word "var",.word "status",.eq] ts)
    let t ← take [.semi,.word "var",.word "name",.eq,.word "String",.dot,
      .word "fromCharCode",.lp,.number 65,.plus,.number i,.rp,.semi] t
    take [.word "name",.plus,.str [32],.plus,.word "status",.rp,.semi] (← host "report" t)
  | _ =>
    let t ← host "report" ts
    let t ← if k.sorts || k = .common then take [.str (label k i),.plus] t else pure t
    take [.rp,.semi] (← wait k i t)

def worker (k : Kind) (i : Nat) (ts : Tokens) : Option Tokens := do
  let v := k.view
  let decl := if k = .mixed then "var" else "const"
  let t ← take [.word "function",.lp,.word "sab",.rp,.lc] (← host "receiveBroadcast" ts)
  let t ← take [.word decl,.word v.name,.eq,.word "new",.word v.ctor,
    .lp,.word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,
    .number k.running,.comma,v.literal 1,.rp,.semi] t
  let t ← statements k i t
  take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t)

def accepted (k : Kind) (i : Nat) (pat : Pattern) : Bool :=
  match fill i pat with
  | none => false
  | some text =>
    match scan text with
    | none => false
    | some ts =>
      match worker k i ts with
      | some [] => true
      | _ => false

def Generated (k : Kind) (i : Nat) (pat : Pattern) (text : Text) :=
  Expanded i pat text ∧ ∃ ts, Scanned text ts ∧ worker k i ts = some []

theorem generated (ok : accepted k i pat = true) :
    ∃ text, Generated k i pat text := by
  unfold accepted at ok
  cases fillOk : fill i pat with
  | none => rw [fillOk] at ok; cases ok
  | some text =>
    rw [fillOk] at ok
    dsimp only at ok
    cases valid : scan text with
    | none => rw [valid] at ok; cases ok
    | some ts =>
      rw [valid] at ok
      dsimp only at ok
      cases step : worker k i ts with
      | none => rw [step] at ok; cases ok
      | some ts' =>
        rw [step] at ok
        cases ts' <;> first | exact ⟨text,expanded fillOk,ts,scanned valid,step⟩ | cases ok

end JsProof.Test262.AtomicBatch
