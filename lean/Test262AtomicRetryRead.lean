import Test262AtomicRetryStart

/-!
Verify the complete outer Script and both while-loop assignments. Every count and status expectation is retained in the parsed program for semantic checking.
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
open AsyncFromSync (take textToken)
open AsyncAtomicPair (annotation)

def Arg.tokens : Arg → List Lexeme
  | .omitted => []
  | .undef => [.comma,.word "undefined"]
  | .nat n => [.comma,.number n]

def call (v : View) (notice : Notice) :=
  take ([.word "Atomics",.dot,.word "notify",.lp,.word v.name] ++
    notice.index.tokens ++ notice.count.tokens ++ [.rp])

def expected : Read Nat
  | ⟨.comma,_⟩::⟨.number n,_⟩::t => do pure (n,← annotation t)
  | _ => none

def gap (v : View) (notice : Notice) : Read Claim := fun t => do
  let t ← call v notice (← AtomicImmediate.same t)
  let (n,t) ← expected t
  pure (.gap notice n,t)

def retry (m : Mode) (i : Nat) : Read Claim := fun t => do
  let t ← take [.word "var",.word "woken",.eq,.number 0,.semi,
    .word "while",.lp,.lp,.word "woken",.eq] t
  let t ← call m.view (m.args i) t
  let t ← take [.rp,.same,.number 0,.rp,.semi] t
  let (n,t) ← expected (← take [.word "woken"] (← AtomicImmediate.same t))
  let t ← take [.rp,.comma] (← host "getReport" (← AtomicImmediate.same t))
  let (s,t) ← textToken t
  pure (.loop (m.args i) n s,← annotation t)

def gapsAt : Mode → Read (List Claim)
  | .shared,t => some ([],t)
  | .split v,t => do
    let (first,t) ← gap v ⟨.nat 1,.omitted⟩ t
    let (second,t) ← gap v ⟨.nat 3,.omitted⟩ t
    pure ([first,second],t)

def checks : Client → Read (List Claim)
  | .idle,t => do
    let (one,t) ← gap .short ⟨.nat 1,.nat 1⟩ t
    pure ([one],t)
  | .pair m,t => do
    let (before,t) ← gapsAt m t
    let (first,t) ← retry m 0 t
    let (second,t) ← retry m 1 t
    pure (before ++ [first,second],t)

def identify : Tokens → Option Client
  | ⟨.word "const",_⟩::_ => some .idle
  | ⟨.word "var",_⟩::⟨.word "WAIT_INDEX",_⟩::_ => some (.pair .shared)
  | t => do
    let t ← take [.word "var",.word "NUMAGENT",.eq,.number 2,.semi,
      .word "var",.word "RUNNING",.eq,.number 4,.semi] t
    match t with
    | ⟨.word "const",_⟩::_ => some (.pair (.split .words))
    | _ => some (.pair (.split .cells))

def parse (t : Tokens) : Option Program := do
  let c ← identify t
  let u ← setup c t
  let w ← workers c u
  let rest ← broadcast c w
  let (items,[]) ← checks c rest | none
  pure ⟨c,items⟩

def Spawned (t : Tokens) (p : Program) (codes : List Text) :=
  ∃ u w rest, identify t = some p.client ∧ setup p.client t = some u ∧
    Children p.client u w codes ∧ broadcast p.client w = some rest ∧
    checks p.client rest = some (p.checks,[]) ∧ codes.length = p.client.agents

theorem consumed (ok : parse t = some p) : ∃ codes, Spawned t p codes := by
  obtain ⟨c,form,ok⟩ := unpack ok
  obtain ⟨u,header,ok⟩ := unpack ok
  obtain ⟨w,kids,ok⟩ := unpack ok
  obtain ⟨rest,broad,ok⟩ := unpack ok
  obtain ⟨⟨items,left⟩,read,ok⟩ := unpack ok
  cases left <;> cases ok
  obtain ⟨codes,children⟩ := generated kids
  exact ⟨codes,u,w,rest,form,header,children,broad,read,children.size⟩

end JsProof.Test262.AtomicRetry
