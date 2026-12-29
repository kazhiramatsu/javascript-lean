import Test262AtomicPermitGate

/-!
Use the existing full-token layout and probe readers. The admitted TypeError test must reach the host decision. A malformed receiver or a mismatched Number or BigInt argument cannot discharge the claim.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicPermit
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (unpack repack)
open Values (Text)
open AtomicAccess (Fault Request Read Location)
open AtomicWaitGate (Pending Record Resume Event Route Next Answer Layout Context Arg Call
  Probe Slot Declarations remember remembered)

abbrev lex := AtomicWaitGate.lex

structure Program where
  big : Bool
  expected : Fault
  deriving Lean.ToExpr, Repr, DecidableEq

def layout (big : Bool) : Layout := ⟨big,true,4⟩

def value (big : Bool) : Arg := if big then .bigZero else .natural 0

def call (big : Bool) : Call := ⟨.natural 0,.wait false (value big) (.natural 0)⟩

def Program.test (p : Program) : Probe := ⟨call p.big,.raised p.expected,none⟩

def project : Layout → Probe → Option Program
  | ⟨true,true,4⟩,⟨⟨.natural 0,.wait false .bigZero (.natural 0)⟩,.raised e,none⟩ =>
    some ⟨true,e⟩
  | ⟨false,true,4⟩,⟨⟨.natural 0,.wait false (.natural 0) (.natural 0)⟩,.raised e,none⟩ =>
    some ⟨false,e⟩
  | _,_ => none

theorem projected {p : Program} :
    project l q = some p ↔ l = layout p.big ∧ q = p.test := by
  constructor
  · intro accepted
    unfold project at accepted
    split at accepted
    · cases accepted; exact ⟨rfl,rfl⟩
    · cases accepted; exact ⟨rfl,rfl⟩
    · cases accepted
  · rintro ⟨rfl,rfl⟩
    cases p with
    | mk big e => cases big <;> rfl

def parse (ts : Tokens) : Option Program := do
  let (l,tail) ← AtomicWaitGate.readLayout ts
  let (q,[]) ← AtomicWaitGate.probe l tail | none
  project l q

def Parsed (ts : Tokens) (p : Program) :=
  ∃ tail, AtomicWaitGate.readLayout ts = some (layout p.big,tail) ∧
    AtomicWaitGate.probe (layout p.big) tail = some (p.test,[])

theorem parse_iff : parse ts = some p ↔ Parsed ts p := by
  constructor
  · intro ok
    obtain ⟨⟨l,tail⟩,header,ok⟩ := unpack ok
    obtain ⟨⟨q,rest⟩,test,ok⟩ := unpack ok
    cases rest with
    | nil =>
      obtain ⟨rfl,rfl⟩ := projected.mp ok
      exact ⟨tail,header,test⟩
    | cons => cases ok
  · rintro ⟨tail,header,test⟩
    exact repack header (repack test (projected.mpr ⟨rfl,rfl⟩))

theorem typed (p : Program) : p.test.valid ⟨false,layout p.big,.none⟩ = true := by
  cases p with
  | mk big expected => cases big <;> cases expected <;> rfl

theorem sizes (big : Bool) :
    (layout big).fixed.record.length = some 4 ∧
    (layout big).fixed.view.Fits (layout big).fixed.size ∧
    (layout big).fixed.size = 4 * (if big then 8 else 4) :=
  AtomicWaitGate.layout (layout big)

end JsProof.Test262.AtomicPermit
