import Test262PromiseBirthFlow

/-!
The mode gate covers all required variants. Observation reads the actual captured values. Every successful trace constrains all checked assertions and the entire allocated interval of the promise table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBirth
open GeneratorMeta (num str key)

-- Only a single successful executor body can be observed in each
-- capture form. Trials with assert.throws have no post-body expressions.
def Result.capture (t : Result) : Option Capture :=
  match t.history with
  | [r] => some r.capture
  | _ => none

def Term.read (t : Result) : Term → Option V
  | .literal x => some (.primitive x)
  | .receiver => do
    let .receiver r ← t.capture | none
    return r
  | .globalThis => some (.object global)
  | .callback reject => do
    let .callbacks x y _ ← t.capture | none
    return if reject then y else x
  | .count => do
    let .callbacks _ _ n ← t.capture | none
    return num n
  | .kind x => do return str (t.final.world.typeof (← x.read t))
  | .arity x => do
    let .object id ← x.read t | none
    t.final.world.data id (key "length")

def Check.holds (t : Result) (c : Check) : Bool :=
  (c.left.read t).any fun x => (c.right.read t).any fun y =>
    decide (Properties.same x y ≠ c.different)

def Program.run (p : Program) (strict : Bool) : Option Result := do
  let s ← prepare p.poisoned
  execute strict s p.code

def Program.accept (p : Program) (t : Result) :=
  !p.code.isEmpty && (p.code.any (fun a => a.expected.isSome) || !p.checks.isEmpty) &&
    p.checks.all (Check.holds t)

def Program.verify (p : Program) (strict : Bool) :=
  (p.run strict).any p.accept

def check (m : Modes) (p : Program) : Bool :=
  (!m.includes false || p.verify false) && (!m.includes true || p.verify true)

structure Success (strict : Bool) (p : Program) (t : Result) : Prop where
  runs : ∃ s, prepare p.poisoned = some s ∧ Steps strict s p.code t
  checks : p.accept t = true

variable {strict : Bool} {p : Program} {t : Result}

theorem run_iff : p.run strict = some t ↔
    ∃ s, prepare p.poisoned = some s ∧ Steps strict s p.code t := by
  constructor
  · intro ok
    obtain ⟨s,start,steps⟩ := Async.bind_some ok
    exact ⟨s,start,steps_iff.mp steps⟩
  · rintro ⟨s,start,steps⟩
    exact thenSome start steps.complete

theorem Success.unique {u} (left : Success strict p t) (right : Success strict p u) :
    t = u := Option.some.inj ((run_iff.mpr left.runs).symm.trans (run_iff.mpr right.runs))

theorem verify_iff : p.verify strict = true ↔ ∃ t, Success strict p t := by
  constructor
  · intro ok
    unfold Program.verify at ok
    cases h : p.run strict <;> rw [h] at ok
    · cases ok
    · exact ⟨_,run_iff.mp h,ok⟩
  · rintro ⟨t,run,checks⟩
    rw [Program.verify,run_iff.mpr run]
    exact checks

theorem check_iff {required : Modes} :
    check required p = true ↔
      ∀ strict, required.includes strict = true → ∃ t, Success strict p t := by
  unfold check
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ strict mode
    apply verify_iff.mp
    cases strict
    · rw [mode] at a; exact a
    · rw [mode] at b; exact b
  · intro modes
    constructor
    · cases m : required.includes false with
      | false => rfl
      | true => exact verify_iff.mpr (modes false m)
    · cases m : required.includes true with
      | false => rfl
      | true => exact verify_iff.mpr (modes true m)

theorem all_checks (xs : List Check) (all : xs.all (Check.holds t) = true) :
    ∀ c ∈ xs, c.holds t = true := by
  intro c m
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    cases m with
    | head => exact all.1
    | tail _ m => exact ih all.2 m

structure Post (p : Program) (t : Result) : Prop where
  events : t.history.map (fun r => r.event.failure) = p.code.map Action.expected
  total : t.final.memory.tasks.fresh = pendingCount p.code
  fresh : ∀ id, id < pendingCount p.code → t.final.memory.tasks.lookup id = some (.pending [])
  noJobs : t.final.memory.tasks.queue = []
  handled : t.final.memory.tasks.unhandled = []
  neverCalled : t.final.memory.claimed = []
  observed : ∀ c ∈ p.checks, c.holds t = true

theorem initial_memory {poison : Bool} {s : State} (start : prepare poison = some s) : s.memory = {} := by
  cases poison
  · cases start; rfl
  · rw [installed.1] at start
    cases start
    rfl

theorem Success.post (ok : Success strict p t) : Post p t := by
  obtain ⟨s,start,steps⟩ := ok.runs
  have claims := ok.checks
  rw [Program.accept,Bool.and_eq_true] at claims
  have mem := steps.ledger
  rw [initial_memory start] at mem
  have data := advance_total {} p.code
  have total : t.final.memory.tasks.fresh = pendingCount p.code := by
    rw [mem,data.1]
    exact Nat.zero_add _
  refine ⟨steps.history,total,?_,?_,?_,?_,all_checks _ claims.2⟩
  · intro i lt
    rw [mem]
    exact advance_after {} p.code i (Nat.zero_le _) (by rw [show ({} : Memory).tasks.fresh = 0 from rfl,Nat.zero_add]; exact lt)
  · rw [mem]; exact data.2.1
  · rw [mem]; exact data.2.2.1
  · rw [mem]; exact data.2.2.2

end JsProof.Test262.PromiseBirth
