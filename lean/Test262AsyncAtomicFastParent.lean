import Test262AsyncAtomicFastDelay

/-!
Read an arbitrary positive number of reports in the parent async callback. Preserve the exact native adoption job order even for a single immediate report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicFast
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished initial Ordered Merge Together counterLog sent)
open Async (Outcome)
open AtomicImmediate (Context Timeout Dispatch Delay Answer Query Response Environment Responds)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)

open AsyncAtomicAgent (adoption adopt adopted read present resuming read_next resumed
  Reading Started Pair paired)

inductive Rest : Ledger → List Bool → List Text → Ledger → Prop where
  | done : Rest s [] [] s
  | next : read s ready x [] = some t → t.queue = [resuming x] →
      present t x = some u → Rest u bs xs z → Rest s (ready::bs) (x::xs) z

theorem rest_total (ok : Reading s v true) (idle : s.queue = [])
    {flags : List Bool} {xs : List Text} (same : flags.length = xs.length) :
    ∃ t, Rest s flags xs t ∧ Reading t v true ∧ t.queue = [] := by
  induction flags generalizing s xs with
  | nil =>
    cases xs with
    | nil => exact ⟨s,.done,ok,idle⟩
    | cons => cases same
  | cons ready flags ih =>
    cases xs with
    | nil => cases same
    | cons x xs =>
      obtain ⟨t,asked,reading,jobs⟩ := read_next ok ready x
      rw [idle] at jobs
      change t.queue = [resuming x] at jobs
      obtain ⟨u,received,next,empty⟩ := resumed reading jobs
      obtain ⟨z,tail,valid,clean⟩ := ih next empty (Nat.succ.inj same)
      exact ⟨_,.next asked jobs received tail,valid,clean⟩

theorem Rest.unique (p : Rest s flags xs t) (q : Rest s flags xs u) : t = u := by
  induction p generalizing u with
  | done => cases q; rfl
  | next a _ b _ ih =>
    cases q with
    | next c _ d tail =>
      cases Option.some.inj (a.symm.trans c)
      cases Option.some.inj (b.symm.trans d)
      exact ih tail

def waiting (subscribed : Bool) : List Job := if subscribed then [] else [adoption]

/-- A single immediately available report can complete the callback
before the adoption job runs. With two or more reports, that job always
precedes the resumption of the second await. -/
inductive Receiving : Ledger → List Bool → List Text → Bool → Ledger → Prop where
  | now : read s true x [adoption] = some a → a.queue = [resuming x,adoption] →
      present a x = some t → Receiving s [true] [x] false t
  | late : read s false x [adoption] = some a → a.queue = [adoption,resuming x] →
      adopt a = some b → present b x = some t → Receiving s [false] [x] true t
  | many : Pair s x y second first t → Rest t bs xs z →
      Receiving s (first::second::bs) (x::y::xs) true z

theorem receives (ok : Started v s) {flags : List Bool} {xs : List Text} (same : flags.length = xs.length) (used : xs ≠ []) :
    ∃ b t, Receiving s flags xs b t ∧ Reading t v b ∧ t.queue = waiting b := by
  cases xs with
  | nil => exact False.elim (used rfl)
  | cons x xs =>
    cases flags with
    | nil => cases same
    | cons a flags =>
      cases xs with
      | nil =>
        cases flags with
        | cons => cases same
        | nil =>
          obtain ⟨t,asked,reading,jobs⟩ := AsyncAtomicAgent.read_total ok.reading a x [adoption]
          rw [ok.empty] at jobs
          cases a with
          | true =>
            change t.queue = [resuming x,adoption] at jobs
            obtain ⟨z,done,valid,idle⟩ := resumed reading jobs
            exact ⟨false,z,.now asked jobs done,valid,idle⟩
          | false =>
            change t.queue = [adoption,resuming x] at jobs
            obtain ⟨u,attached,watch,ready⟩ := adopted reading jobs
            obtain ⟨z,done,valid,idle⟩ := resumed watch ready
            exact ⟨true,z,.late asked jobs attached done,valid,idle⟩
      | cons y ys =>
        cases flags with
        | nil => cases same
        | cons b bs =>
          obtain ⟨t,firstTwo,reading,idle⟩ := paired ok x y a b
          obtain ⟨z,tail,valid,clean⟩ := rest_total reading idle (Nat.succ.inj (Nat.succ.inj same))
          exact ⟨true,z,.many firstTwo tail,valid,clean⟩

theorem Receiving.bound (ok : Receiving s flags xs b t) :
    b = false ↔ flags = [true] := by
  cases ok with
  | now => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | late | many => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩

end JsProof.Test262.AsyncAtomicFast
