import Test262AsyncAtomicBoundaryWorkerRead

/-!
Both Script modes retain the entire startup template, three ordered waits in the parent and each asserted string. The pinned helper functions and pristine realm are required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicBoundary
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicViews (Generator Shape span History Instruction Boundary Accessed memory)
open Objects.TypedArrays (Element Witness)
open TypedArrayResize (format)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicImmediate (Answer)
open AsyncFromSync (take tight textToken)
open AtomicAgent (host)

def preamble (t : Tokens) := do
  let (true,t) ← AtomicWaitGate.announce t | none
  host "start" t

def collectThree (t : Tokens) : Option Tokens := do
  let t ← asyncBody (← take [.rp,.semi,.word "asyncTest",.lp] t)
  let t ← take [.word "const",.word "outcomes",.eq,.lb,.rb,.semi,.word "for",.lp,
      .word "let",.word "i",.eq,.number 0,.semi,.word "i",.word "<",.number 3,
      .semi,.word "i"] t
  let t ← take [.increment,.rp,.lc,.word "outcomes",.dot,.word "push",.lp,
      .word "await"] (← tight t)
  take [.rp,.rp,.semi,.rc] (← host "getReportAsync" t)

def same (i : Nat) : Read Text := fun t => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "outcomes",
      .lb,.number i,.rb,.comma] t
  let (expected,t) ← textToken t
  let (_,t) ← textToken (← take [.comma] t)
  pure (expected,← take [.rp,.semi] t)

def checks : Read (List Text) := fun t => do
  let (x,t) ← same 0 (← collectThree t)
  let (y,t) ← same 1 t
  let (z,t) ← same 2 t
  pure ([x,y,z],← take [.rc,.rp,.semi] t)

def readProgram : Read Program := fun t => do
  let t ← preamble t
  let (text,t) ← TemplateValues.Read.simple t
  let (big,gs) ← worker text
  let (xs,t) ← checks t
  pure (⟨big,gs,xs⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

def Spawned (tokens : Tokens) (p : Program) (text : Text) : Prop :=
  ∃ a b workerTokens tail, preamble tokens = some a ∧
    TemplateValues.Read.simple a = some (text,b) ∧
    (∀ u ∈ text, u < 128) ∧
    Numeral.Scanner.Stream.Scanned workerToken false (text.map Char.ofNat) workerTokens ∧
    header workerTokens = some ((p.big,p.indices),tail) ∧
    body p.big tail = some [] ∧ checks b = some (p.checks,[])

theorem generated (ok : parse tokens = some p) : ∃ text, Spawned tokens p text := by
  obtain ⟨a,start,ok⟩ := unpack (consumed ok)
  obtain ⟨⟨text,b⟩,code,ok⟩ := unpack ok
  obtain ⟨⟨big,gs⟩,read,ok⟩ := unpack ok
  obtain ⟨⟨xs,t⟩,complete,ok⟩ := unpack ok
  cases ok
  obtain ⟨ts,rest,input,head,loop⟩ := worker_consumed read
  obtain ⟨safe,inner⟩ := worker_scanned input
  exact ⟨text,a,b,ts,rest,start,code,safe,inner,head,loop,complete⟩

end JsProof.Test262.AsyncAtomicBoundary
