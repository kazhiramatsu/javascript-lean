import Test262AtomicRetryProgress
import Test262AsyncAtomicLocationMemory

/-!
Shared readiness words for one through four waiters. Both element codecs carry the exact previous value and publish a one-step increase in an admitted SC execution.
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

open AtomicAgent (Ordered)

def inc (v : View) (i : Nat) : Record :=
  ⟨⟨.arithmetic false (v.word 1),.discard⟩,i,⟨.modify,i,i+1⟩⟩

theorem increment (v : View) (small : i < 4) :
    (inc v i).Checked v.format ∧
    v.format.box (inc v i).reply.result = (v.word i).value := by
  have bound : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    cases i with
    | zero => exact .inl rfl
    | succ i =>
      cases i with
      | zero => exact .inr (.inl rfl)
      | succ i =>
        cases i with
        | zero => exact .inr (.inr (.inl rfl))
        | succ i =>
          cases i with
          | zero => exact .inr (.inr (.inr rfl))
          | succ i =>
            have lt := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ small)))
            exact (Nat.not_lt_zero _ lt).elim
  rcases bound with rfl|rfl|rfl|rfl <;> cases v <;>
    exact ⟨⟨AtomicCell.transfer_iff.mp rfl,rfl⟩,rfl⟩

/-- Unlike safeBroadcastAsync, safeBroadcast and waitUntil together use
one successful readiness load. Failed loads may occur at any earlier level. -/
inductive Ready (v : View) (total : Nat) : Nat → List Record → Prop where
  | seen : Ready v total total [inspected v.layout total]
  | spin : i < total → Ready v total i rs →
      Ready v total i (inspected v.layout i :: rs)
  | add : i < total → Ready v total (i+1) rs → Ready v total i (inc v i :: rs)

theorem Ready.ordered (ok : Ready v total i rs) : Ordered rs := by
  induction ok with
  | seen =>
    intro r mem
    cases mem with
    | head => rfl
    | tail _ never => cases never
  | spin _ _ ih | add _ _ ih =>
    intro r mem
    cases mem with
    | head => rfl
    | tail _ more => exact ih _ more

theorem Ready.serial (ok : Ready v total i rs) (size : total ≤ 4)
    (span : Span) (width : span.width = v.format.width) (before : span.read h = i) :
    ∃ t, Serial v.format span rs h t ∧ span.read t = total := by
  induction ok generalizing h with
  | seen => exact ⟨h,.cons before ⟨.read,rfl⟩ .nil,before⟩
  | spin _ _ ih =>
    obtain ⟨t,serial,after⟩ := ih before
    exact ⟨t,.cons before ⟨.read,rfl⟩ serial,after⟩
  | add lt _ ih =>
    have valid := (increment v (Nat.lt_of_lt_of_le lt size)).1
    have next := Record.observes valid width before
    obtain ⟨t,serial,after⟩ := ih next
    exact ⟨t,.cons before valid serial,after⟩

def repeatLoad (v : View) (i : Nat) (rs : List Record) : Nat → List Record
  | 0 => rs
  | n+1 => inspected v.layout i :: repeatLoad v i rs n

theorem Ready.repeat (ok : Ready v total i rs) (lt : i < total) (n : Nat) :
    Ready v total i (repeatLoad v i rs n) := by
  induction n with
  | zero => exact ok
  | succ _ ih => exact .spin lt ih

def two (v : View) (i j : Nat) :=
  repeatLoad v 0 (inc v 0 :: repeatLoad v 1 [inc v 1,inspected v.layout 2] j) i

theorem two_ready (v : View) (i j : Nat) : Ready v 2 0 (two v i j) :=
  .repeat (.add (by decide) (.repeat (.add (by decide) .seen) (by decide) j)) (by decide) i

end JsProof.Test262.AtomicRetry
