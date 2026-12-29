import Test262AtomicBatchRun

/-!
Positive and negative witnesses observe the same initial readiness value and the same memory layout. The sole distinguishing condition is whether all registrations have already taken place.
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

open AtomicRetry (fresh Ready Weave Joint Clear)

variable {p : Program} {k : Kind} {ids early late : List Nat}

theorem returned (k : Kind) (early late ids : List Nat) :
    (outcome k early late ids).verdict = .returned ↔ late = [] := by
  cases late with
  | nil => exact iff_of_true rfl rfl
  | cons => exact iff_of_false (by intro bad; cases bad) (by intro bad; cases bad)

theorem Runs.result (ok : Runs strict p n) (cut : Schedule p.kind early late)
    (posted : ids.Perm early) :
    (∃ obs, Observed p (ring p.kind early fresh).1 ids obs ∧ obs.verdict = .returned) ↔
      late = [] := by
  constructor
  · rintro ⟨obs,observed,verdict⟩
    rw [(ok.reactions _ _ _ cut posted _).mp observed] at verdict
    exact (returned ..).mp verdict
  · intro done
    exact ⟨_,(ok.reactions _ _ _ cut posted _).mpr rfl,(returned ..).mpr done⟩

/-- A projection of a complete history. Workers which arrive after notify
stay pending. Only early agents publish reports. Order of publication
need not be the order in the atomic wait list. -/
structure Witness (p : Program) (early late ids : List Nat) (obs : Observation) : Prop where
  split : Schedule p.kind early late
  posted : ids.Perm early
  observable : Observed p (ring p.kind early fresh).1 ids obs
  count : (ring p.kind early fresh).1 = early.length
  pending : (remain p.kind early late fresh).waiting p.kind.key = late.map held
  signals : (remain p.kind early late fresh).events = early.map called
  memory : ∀ little, ∃ rs actions t,
    Ready p.kind.view p.kind.agents.length 0 rs ∧ Weave (early ++ late) rs actions ∧
    Joint (p.kind.span little) actions zeros t ∧
    Clear (p.kind.span little) t ∧ (p.kind.span little).count.read t = p.kind.agents.length

theorem Runs.witness (ok : Runs strict p n) (cut : Schedule p.kind early late)
    (posted : ids.Perm early) :
    Witness p early late ids (outcome p.kind early late ids) := by
  obtain ⟨pending,signals,_,_⟩ := remaining cut (s := fresh) rfl
  exact ⟨cut,posted,(ok.reactions _ _ _ cut posted _).mpr rfl,
    (selected cut (s := fresh) rfl).1,pending,signals,fun little => possible little cut⟩

theorem Runs.yes (ok : Runs strict p n) :
    Witness p p.kind.agents [] p.kind.agents
      ⟨.returned,n,expected p.kind,[]⟩ := by
  rw [ok.checks]
  have plan : Schedule p.kind p.kind.agents [] := by
    unfold Schedule
    rw [List.append_nil]
  exact ok.witness plan (.refl _)

theorem Runs.no (ok : Runs strict p n) :
    Witness p [] p.kind.agents [] ⟨.wrongCount 0 p.claim,1,[],[]⟩ := by
  have plan : Schedule p.kind [] p.kind.agents := .refl p.kind.agents
  have observed := ok.witness plan (.refl _)
  rw [ok.amount]
  have failure : outcome p.kind [] p.kind.agents [] =
      ⟨.wrongCount 0 p.kind.agents.length,1,[],[]⟩ := by
    cases p.kind <;> rfl
  exact failure ▸ observed

theorem Runs.partial (ok : Runs strict p n) (cut : Schedule p.kind early (x::late))
    (posted : ids.Perm early) :
    Witness p early (x::late) ids
      ⟨.wrongCount early.length p.claim,1,[],ids.map (message p.kind)⟩ := by
  rw [ok.amount]
  exact ok.witness cut posted

end JsProof.Test262.AtomicBatch
