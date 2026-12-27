import Test262AsyncPromiseCapabilityRun

/-!
Give every slot a specified final state, including the genuinely pending per-element promise. The returned object of the derived case is checked before its asynchronous observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (World Tag)
open Async (Outcome)

inductive Cell where
  | settled (outcome : Outcome)
  | pending
  deriving Repr, DecidableEq

def Cell.value : Cell → Async.Promise Tag
  | .settled r => .settled r
  | .pending => .pending []

def cell (w : World) (i : Nat) : Option Cell :=
  match w.tasks.lookup i with
  | some (.settled r) => some (.settled r)
  | some (.pending []) => some .pending
  | _ => none

def ledger (w : World) (i : Nat) : List Cell → Bool
  | [] => i == w.tasks.fresh
  | c :: cs => decide (cell w i = some c) && ledger w (i+1) cs

def Layout (w : World) (i : Nat) : List Cell → Prop
  | [] => i = w.tasks.fresh
  | c :: cs => w.tasks.lookup i = some c.value ∧ Layout w (i+1) cs

theorem cell_iff {w : World} {i : Nat} {c : Cell} :
    cell w i = some c ↔ w.tasks.lookup i = some c.value := by
  unfold cell
  cases h : w.tasks.lookup i with
  | none => constructor <;> intro h <;> cases h
  | some slot =>
    cases slot with
    | settled => cases c <;> constructor <;> intro h <;> cases h <;> rfl
    | pending ks =>
      cases ks <;> cases c <;> constructor <;> intro h <;> cases h <;> rfl

theorem ledger_iff {w : World} {i : Nat} {cs : List Cell} :
    ledger w i cs = true ↔ Layout w i cs := by
  induction cs generalizing i with
  | nil =>
    rw [ledger,Layout]
    exact ⟨Nat.eq_of_beq_eq_true,fun h => by rw [h]; exact Nat.beq_refl _⟩
  | cons c cs ih =>
    rw [ledger,Layout,Bool.and_eq_true,decide_eq_true_iff,cell_iff,ih]

def completeCell := Cell.settled Async.unitResult

def File.layout (f : File) : List Cell :=
  let target := Cell.settled f.expected
  match f with
  | .derived => [target]
  | .aborted .. => [target,.pending,completeCell,completeCell]
  | .exhausted .. => [target,completeCell,completeCell]
  | .custom .. => [completeCell,target,completeCell]
  | _ => [target,completeCell]

def File.complete (f : File) (s : Snapshot) : Bool :=
  ledger s.world 0 f.layout &&
  decide (s.world.host.reports = [Async.undef]) &&
  decide (s.world.verdict = .complete)

def File.Success (f : File) (last : Snapshot) : Prop :=
  f.Execution last ∧ f.complete last = true

def File.check (f : File) := f.run.any f.complete

theorem File.check_iff (f : File) : f.check = true ↔ ∃ last, f.Success last := by
  unfold check
  constructor
  · intro h
    cases run : f.run with
    | none => rw [run] at h; cases h
    | some last =>
      rw [run] at h
      exact ⟨last,(f.run_iff last).mp run,h⟩
  · rintro ⟨last,run,h⟩
    rw [(f.run_iff last).mpr run]
    exact h



structure File.Post (f : File) (s : Snapshot) : Prop where
  start : Prepared f s.ready
  slots : Layout s.world 0 f.layout
  delivered : s.world.tasks.lookup s.ready.target.source.dest = some (.settled f.expected)
  drained : s.world.tasks.queue = []
  once : ∀ id, PromiseMethod.wins id s.world.trace ≤ 1
  noUnhandled : s.world.tasks.unhandled = []
  checks : s.world.host.checks = true
  reports : s.world.host.reports = [Async.undef]

theorem File.Success.post {f : File} {s : Snapshot} (ok : f.Success s) : f.Post s := by
  obtain ⟨run,done⟩ := ok
  unfold complete at done
  obtain ⟨ok,status⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨slots,notices⟩ := Bool.and_eq_true_iff.mp ok
  have cells := ledger_iff.mp slots
  have valid : s.world.verdict = .complete := of_decide_eq_true status
  unfold PromiseMethod.World.verdict at valid
  cases drained : s.world.tasks.queue with
  | cons => rw [drained] at valid; cases valid
  | nil =>
    rw [drained] at valid
    obtain ⟨_,_,handled,checked,_⟩ := (Async.verdict_iff .normal s.world.observed).mp valid
    refine ⟨run.prepared,cells,?_,drained,run.atMostOnce,handled,checked,of_decide_eq_true notices⟩
    rw [run.prepared.target]
    cases f with
    | custom => exact cells.2.1
    | _ => exact cells.1

theorem inner_pending {n calls wrong} {s : Snapshot}
    (ok : (File.aborted n calls wrong).Success s) :
    s.world.tasks.lookup 0 = some (.settled (.rejected thrown)) ∧
    s.world.tasks.lookup 1 = some (.pending []) ∧ s.world.tasks.fresh = 4 ∧
    s.world.tasks.queue = [] ∧ s.world.tasks.unhandled = [] := by
  have h := ok.post.slots
  exact ⟨h.1,h.2.1,h.2.2.2.2.symm,ok.post.drained,ok.post.noUnhandled⟩

theorem external_object {s : Snapshot} (ok : File.derived.Success s) :
    s.ready.target.returned = .object 0 ∧ s.world.tasks.fresh = 1 ∧
      s.world.host.trace = [.check true,.check true,.done Async.undef] := by
  have h := ok.1
  have known : File.derived.run = some s := File.derived.run_iff s |>.mpr h
  have raw : ∃ t, File.derived.run = some t ∧
      t.world.host.trace = [.check true,.check true,.done Async.undef] := ⟨_,rfl,rfl⟩
  obtain ⟨t,eq,events⟩ := raw
  rw [known] at eq
  cases eq
  exact ⟨congrArg Target.returned ok.post.start.target,ok.post.slots.2.symm,events⟩

end JsProof.Test262.AsyncPromiseCapability
