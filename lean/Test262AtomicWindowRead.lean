import Test262AtomicWindowRun

/-!
Two full token streams. The outer start argument is one closed cooked template segment. The only new inner token is / immediately before a minus. Comments remain on the existing lexer path. Preserve ASI and prohibit line breaks before all outer and nested arrows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWindow
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected)
open AtomicViews (Generator span layout indexOf)
open AtomicSuspend (finish2023 mismatch timed)
open AtomicImmediate (choose omitted)
open AtomicViews (History fill)
open AtomicNotify (Waiter)
open AsyncFromSync (take tight textToken)
open AtomicAgent (host)

abbrev lex := AtomicAgent.lex

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '/','-'::tail => some (.symbol (.word "/"),'-'::tail)
  | _,_ => AtomicAgent.part line c cs

def scanWorker (s : Text) : Option Tokens := do
  guard (s.all fun u => u < 128)
  Numeral.Scanner.Stream.scan part (s.length+1) false (s.map Char.ofNat)

theorem worker_scanned (ok : scanWorker s = some ts) :
    (∀ u ∈ s, u < 128) ∧
    Numeral.Scanner.Stream.Scanned part false (s.map Char.ofNat) ts := by
  obtain ⟨_,valid,run⟩ := unpack ok
  exact ⟨fun u mem => of_decide_eq_true ((Values.checked_all _ _).mp
    (GeneratorMeta.guarded valid) u mem),Numeral.Scanner.Stream.sound run⟩

def arrow (t : Tokens) := do take [.arrow] (← tight t)

def generator : Read Generator := fun t => do
  let t ← arrow (← take [.lp,.word "view",.rp] t)
  match t with
  | ⟨.number 0,_⟩::more =>
    pure (.negativeZero,← take [.word "/",.minus,.number 1] more)
  | ⟨.str s,_⟩::more =>
    guard (s = ascii "-0")
    pure (.minusText,more)
  | ⟨.word "view",_⟩::more =>
    pure (.last,← take [.dot,.word "length",.minus,.number 1] more)
  | _ =>
    let ⟨.word key,_⟩::tail ← take [.lp,.lc] t | none
    let tail ← arrow (← take [.colon,.lp,.rp] tail)
    match key with
    | "valueOf" => pure (.object .callFirst,← take [.number 0,.rc,.rp] tail)
    | "toString" =>
      let tail ← take [.str (ascii "0"),.comma,.word "valueOf",.colon,.word "false"] tail
      pure (.object .callSecond,← take [.rc,.rp] tail)
    | _ => none

def generators : Nat → Read (List Generator)
  | 0,_ => none
  | n+1,t => do
    let (g,t) ← generator t
    match t with
    | ⟨.comma,_⟩::more =>
      let (gs,t) ← generators n more
      pure (g::gs,t)
    | ⟨.rb,_⟩::more => pure ([g],more)
    | _ => none

def globals : Read (List Generator) := fun t => do
  let t ← take [.word "var",.word "sab",.eq,.word "new",.word "SharedArrayBuffer",
    .lp,.number 1024,.rp,.semi] t
  let t ← take [.word "var",.word "ab",.eq,.word "new",.word "ArrayBuffer",
    .lp,.number 16,.rp,.semi] t
  let (gs,t) ← generators 16 (← take [.word "var",.word "good_indices",.eq,.lb] t)
  let t ← take [.semi,.word "var",.word "view",.eq,.word "new",.word "Int32Array",
    .lp,.word "sab",.comma,.number 32,.comma,.number 20,.rp,.semi] t
  pure (gs,← take [.word "view",.lb,.number 0,.rb,.eq,.number 0,.semi] t)

def report (args : List Lexeme) : Read Text := fun t => do
  let (label,t) ← textToken (← host "report" t)
  let t ← take [.plus,.word "Atomics",.dot,.word "wait",.lp,.word "view",.comma] t
  pure (label,← take [.rp,.rp] (← take args t))

def separator : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨.word "$262",true⟩::t => some (⟨.word "$262",true⟩::t)
  | _ => none

def forOf : Read Text := fun t => do
  let t ← take [.word "for",.lp,.word "let",.word "IdxGen",.word "of",.word "good_indices",.rp,.lc] t
  let t ← take [.word "let",.word "Idx",.eq,.word "IdxGen",.lp,.word "view",.rp,.semi] t
  let t ← take [.word "view",.dot,.word "fill",.lp,.number 0,.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "store",.lp,.word "view",.comma,.word "Idx",
    .comma,.number 37,.rp,.semi] t
  let (c,t) ← report [.word "Idx",.comma,.number 0] t
  pure (c,← take [.semi,.rc] t)

def readWorker : Read Worker := fun t => do
  let (gs,t) ← globals t
  let (a,t) ← report [.number 0,.comma,.number 0,.comma,.number 0] t
  let (b,t) ← report [.number 0,.comma,.number 37,.comma,.number 0] (← separator t)
  let (c,t) ← forOf (← take [.semi] t)
  let (last,t) ← textToken (← host "report" t)
  let t ← host "leaving" (← take [.rp,.semi] t)
  pure (⟨gs,a,b,c,last⟩,← take [.rp,.semi] t)

def child (s : Text) : Option Worker := do
  let ts ← scanWorker s
  let (w,[]) ← readWorker ts | none
  pure w

def parent (w : Worker) : Read Program := fun t => do
  let ([a,b],t) ← AtomicAgent.readChecks .plain 3 (← take [.rp,.semi] t) | none
  let t ← take [.word "var",.word "r",.semi,.word "while",.lp,.lp,.word "r",.eq] t
  let (stop,t) ← textToken (← take [.rp,.rp,.word "!=="] (← host "getReport" t))
  let t ← AtomicImmediate.same (← take [.rp,.lc] t)
  let (c,t) ← textToken (← take [.word "r",.comma] t)
  let (_,t) ← textToken (← take [.comma] t)
  pure (⟨w,a,b,c,stop⟩,← take [.rp,.semi,.rc] t)

theorem parent_worker (ok : parent w t = some (p,left)) : p.worker = w := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨xs,t⟩,_,ok⟩ := unpack ok
  cases xs with
  | nil => cases ok
  | cons _ ys =>
    cases ys with
    | nil => cases ok
    | cons _ tail =>
      cases tail with
      | cons => cases ok
      | nil =>
        repeat obtain ⟨_,_,ok⟩ := unpack ok
        cases ok
        rfl

def parse (ts : Tokens) : Option Program := do
  let pre ← host "start" ts
  let (s,t) ← AtomicAgent.expand .plain 1 true pre
  let w ← child s
  let (p,[]) ← parent w t | none
  pure p

theorem consumed (ok : parse ts = some p) :
    ∃ pre t s tokens, host "start" ts = some pre ∧
      AtomicAgent.Expanded .plain true pre s t ∧ (∀ u ∈ s, u < 128) ∧
      Numeral.Scanner.Stream.Scanned part false (s.map Char.ofNat) tokens ∧
      readWorker tokens = some (p.worker,[]) ∧ parent p.worker t = some (p,[]) := by
  obtain ⟨pre,startup,ok⟩ := unpack ok
  obtain ⟨⟨s,t⟩,expanded,ok⟩ := unpack ok
  obtain ⟨w,worker,ok⟩ := unpack ok
  obtain ⟨tokens,scan,worker⟩ := unpack worker
  obtain ⟨⟨_,tail⟩,read,worker⟩ := unpack worker
  obtain ⟨⟨_,more⟩,hostRead,ok⟩ := unpack ok
  obtain ⟨safe,scanned⟩ := worker_scanned scan
  cases more <;> cases ok
  cases tail <;> cases worker
  rw [parent_worker hostRead]
  exact ⟨pre,t,s,tokens,startup,AtomicAgent.expanded expanded,safe,scanned,read,hostRead⟩

end JsProof.Test262.AtomicWindow
