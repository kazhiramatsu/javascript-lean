import Test262BufferProtectHooks

/-!
The conversion trace is local to each freshly reset calls array. Distinct buffer bindings project to their respective slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferProtect
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

inductive Task where
  | query (before after repeated : Bool)
  | denied (action : Action) (called : Bool)
  | reentry
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  task : Task
  size : Nat
  arg : Nat := 0
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Profile where
  | detached | protect | reentry
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.profile (p : Program) :=
  match p.task with
  | .query .. => Profile.detached
  | .denied .. => Profile.protect
  | .reentry => Profile.reentry

inductive Sample where
  | read (v : Bool)
  | caught (why : Fault) (retained : Buffer) (log : Log)
  deriving Repr, DecidableEq

def observe (b : Buffer) : Option Sample := do
  let .observed v := enter .getter (some b) | none
  return .read v

def caught (x : Answer × Log) : Option Sample := do
  let .error e := x.1.result | none
  match e with
  | .range | .raised _ => none
  | _ => return .caught e x.1.source x.2

def execute (p : Program) : Option (List Sample) := do
  let slot ← Slots.create false p.size none
  let b : Buffer := ⟨slot,false⟩
  match p.task with
  | .query .. =>
    let before ← observe b
    let (⟨old,.ok target⟩,[]) ← transfer .immutable b sameLength ([] : Log) | none
    let after ← observe target
    let again ← detach old
    return [before,after,← observe again]
  | .denied a _ =>
    let (⟨_,.ok target⟩,[]) ← transfer .immutable b sameLength ([] : Log) | none
    let one ← command a target (first a) []
    let prior ← caught one
    let two ← command a one.1.source (hook p.arg false) one.2
    return [prior,← caught two]
  | .reentry =>
    let prior ← detach b
    let (⟨_,.ok target⟩,[]) ← transfer .immutable b sameLength ([] : Log) | none
    let d ← transfer .immutable prior (hook p.arg false) []
    let frozen ← transfer .immutable target (hook p.arg false) []
    let during ← transfer .immutable b (hook p.arg true) []
    return [← caught d,← caught frozen,← caught during]

def Program.transcript (p : Program) : List Sample :=
  match p.task with
  | .query .. => [.read false,.read true,.read false]
  | .denied a _ => [.caught (reason a) (held p.size) [],
                     .caught (reason a) (held p.size) (expected a)]
  | .reentry => [.caught .detached empty [.valueOf],.caught .immutable (held p.size) [.valueOf],
                   .caught .detached empty [.valueOf,.detach]]

def Program.asserted (p : Program) : Prop :=
  match p.task with
  | .query x y z => x = false ∧ y = true ∧ z = false
  | .denied a yes => yes = decide (a ≠ .resize)
  | .reentry => True

def tests (t : Task) : List Sample → Bool
  | [.read a,.read b,.read c] =>
    match t with
    | .query x y z => decide (a = x ∧ b = y ∧ c = z)
    | _ => false
  | [.caught _ _ [],.caught _ _ log] =>
    match t with
    | .denied _ called => decide (log = if called then [.valueOf] else [])
    | _ => false
  | [.caught _ _ [.valueOf],.caught _ _ [.valueOf],.caught _ _ [.valueOf,.detach]] =>
    decide (t = .reentry)
  | _ => false

theorem tests_iff (p : Program) :
    tests p.task p.transcript = true ↔ p.asserted := by
  obtain ⟨t,n,k⟩ := p
  cases t with
  | query x y z => cases x <;> cases y <;> cases z <;> simp [Program.asserted,Program.transcript,tests]
  | denied a yes => cases a <;> cases yes <;> simp [Program.asserted,Program.transcript,tests,expected]
  | reentry => exact ⟨fun _ => trivial,fun _ => rfl⟩

theorem execute_exact (p : Program) (s : p.size ≤ 65536) (k : p.arg ≤ 65536) :
    execute p = some p.transcript := by
  obtain ⟨task,n,arg⟩ := p
  change n ≤ _ at s
  change arg ≤ _ at k
  have alloc : Slots.create false n none = some (.array n none) := by
    have lt : n < 2^53 := Nat.lt_of_le_of_lt s (by decide)
    rw [Slots.create,Option.getD_none,ite_eq_left (show n ≤ n ∧ n < 2^53 from ⟨Nat.le_refl _,lt⟩)]
    rfl
  have detached : detach (raw n) = some empty := rfl
  obtain ⟨gone,blocked,during⟩ := rejects_after_value n k
  cases task with
  | query =>
    rw [execute]
    apply GeneratorMeta.repack alloc
    apply GeneratorMeta.repack (show observe (raw n) = some (.read false) from rfl)
    apply GeneratorMeta.repack (first_locked s)
    rfl
  | denied a c =>
    rw [execute]
    apply GeneratorMeta.repack alloc
    apply GeneratorMeta.repack (first_locked s)
    apply GeneratorMeta.repack (initial_rejection a n)
    have caughtOne : caught (⟨held n,.error (reason a)⟩,[]) =
        some (.caught (reason a) (held n) []) := by cases a <;> rfl
    apply GeneratorMeta.repack caughtOne
    apply GeneratorMeta.repack (second_rejection a n k)
    cases a <;> rfl
  | reentry =>
    rw [execute]
    apply GeneratorMeta.repack alloc
    apply GeneratorMeta.repack detached
    apply GeneratorMeta.repack (first_locked s)
    apply GeneratorMeta.repack gone
    apply GeneratorMeta.repack blocked
    apply GeneratorMeta.repack during
    rfl

def run (_strict : Bool) (p : Program) : Option (List Sample) :=
  if p.size ≤ 65536 ∧ p.arg ≤ 65536 then
    match execute p with
    | none => none
    | some os => if tests p.task os then some os else none
  else none

structure Runs (_strict : Bool) (p : Program) (os : List Sample) : Prop where
  limits : p.size ≤ 65536 ∧ p.arg ≤ 65536
  transcript : os = p.transcript
  asserted : p.asserted

theorem Runs.uniform {mode p os} (ok : Runs mode p os) (other : Bool) :
    Runs other p os := ⟨ok.limits,ok.transcript,ok.asserted⟩

theorem Runs.observed {mode p os} (ok : Runs mode p os) :
    execute p = some os ∧ tests p.task os = true := by
  rw [ok.transcript]
  exact ⟨execute_exact p ok.limits.1 ok.limits.2,(tests_iff _).mpr ok.asserted⟩

theorem run_iff {mode p os} : run mode p = some os ↔ Runs mode p os := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    · rename_i bound
      rw [execute_exact _ bound.1 bound.2] at ok
      change (if tests p.task p.transcript then some p.transcript else none) = some os at ok
      split at ok
      · rename_i passed
        exact ⟨bound,(Option.some.inj ok).symm,(tests_iff _).mp passed⟩
      · cases ok
    · cases ok
  · intro ok
    rw [run,ite_eq_left ok.limits,ok.observed.1]
    exact ite_eq_left ok.observed.2

end JsProof.Test262.BufferProtect
