import Test262AsyncAtomicBoundaryDone

/-!
Read all indices independently of the public assertions. Reuse the byte-level probe so that the final comparison sees the stored word, including after an aliasing iteration.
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
open AsyncAtomicAgent (Ledger unit message queue resuming present read pop popped)
open AtomicAgent (Mail Steps Finished)
open Async (Outcome)

/-- The code runs under the inner Script's ordinary goal even when
the outer harness runs its strict variant. -/
structure Program where
  big : Bool
  indices : List Generator
  checks : List Text
  deriving Lean.ToExpr, Repr

def collectResults (big : Bool) : List Generator → Option (List Text)
  | [] => some []
  | g::gs => do
    let n ← g.raw
    let .ok i := AtomicAccess.numberIndex n | none
    guard (i < 20)
    let r ← (loop big).probe (element big)
    let answer ← wait big (literal big 0) .omitted r.result
    pure (answer.string::(← collectResults big gs))

theorem collected (big : Bool) (gs : List Generator) :
    collectResults big gs = some (AsyncAtomicFast.messages (results gs)) := by
  have probe : (loop big).probe (element big) = some ⟨.read,37,37⟩ := by cases big <;> rfl
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨n,raw,index,_,_⟩ := two_indices big g
    rw [collectResults,raw]
    dsimp only [Bind.bind,Option.bind]
    rw [index]
    exact repack (show guard (g.index < 20) = some () by rw [guard,ite_eq_left g.bound]; rfl)
      (repack probe (repack (immediate big).2.2 (repack ih rfl)))

def evaluate (p : Program) : Option (List Text) := do
  let a ← wait p.big (literal p.big 0) (.literal .zero) 0
  let b ← wait p.big (literal p.big 37) (.literal .zero) 0
  let xs ← collectResults p.big p.indices
  pure (outputs a.string b.string xs)

theorem evaluated (p : Program) : evaluate p = some (reports p.indices) :=
  repack (immediate p.big).1 (repack (immediate p.big).2.1 (repack (collected ..) rfl))

def run (_strict : Bool) (p : Program) : Option Nat := do
  let msgs ← evaluate p
  guard (msgs = p.checks)
  pure (1 + msgs.length)

structure Runs (_strict : Bool) (p : Program) (count : Nat) : Prop where
  expected : reports p.indices = p.checks
  tests : count = 4
  worker : ∀ little, ∃ k out, Produced p.big little p.indices zeros p.checks k out

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    obtain ⟨_,calculated,ok⟩ := unpack ok
    cases Option.some.inj ((evaluated _).symm.trans calculated)
    obtain ⟨_,compared,ok⟩ := unpack ok
    cases ok
    have same : reports p.indices = p.checks := by
      rw [guard] at compared
      split at compared
      · assumption
      · cases compared
    exact ⟨same,rfl,fun little => by rw [← same]; exact produce ..⟩
  · intro ok
    exact repack (evaluated _) (repack (show guard (reports p.indices = p.checks) = some ()
      by rw [guard,ite_eq_left ok.expected]; rfl) (by rw [ok.tests]; rfl))

inductive Counts : Number → Nat → Prop where
  | stop : i.lt (.ofNat 3) = false → Counts i 0
  | next : i.lt (.ofNat 3) = true →
      Compound.ArithmeticNumber.sum i (.ofNat 1) = some j →
      Counts j n → Counts i (n+1)

theorem three : Counts (.ofNat 0) 3 :=
  .next (j := .ofNat 1) rfl (by kernel_rfl)
    (.next (j := .ofNat 2) rfl (by kernel_rfl)
      (.next (j := .ofNat 3) rfl (by kernel_rfl) (.stop rfl)))

end JsProof.Test262.AsyncAtomicBoundary
