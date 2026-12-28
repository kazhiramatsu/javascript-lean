import Test262JumpLineLaws
import Test262Assert

/-!
Each dynamic assertion consumes an actual observed counter and the numeric expectation at this source site. All four checks must finish in sequence. Read counts persist even across resets of var loop heads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLine
open JsProof.Values (Text)
open GeneratorMeta (unpack repack guarded)

structure Job where
  site : Site
  newline : Bool
  expected : Nat
  message : Text
  deriving Lean.ToExpr

structure Program where
  again : Bool
  jobs : List Job
  deriving Lean.ToExpr

def agrees (n want : Nat) := Harness.same (.number (.ofNat n)) (.number (.ofNat want))

def row (again : Bool) (j : Job) (s : State) : Option State := do
  let (.normal (some (.primitive .undef)),t) ← run again j.site j.newline s | none
  let n ← current again t
  guard (agrees n j.expected)
  pure t

def sample (newline : Bool) : Nat := if newline then 2 else 1

theorem one {again j s t} :
    row again j s = some t ↔
      run again j.site j.newline s = some (.normal (some .undef),t) ∧
      current again t = some (sample j.newline) ∧ t.reads = s.reads ∧
      agrees (sample j.newline) j.expected = true := by
  rw [row,execution]
  constructor
  · intro h
    obtain ⟨_,first,h⟩ := unpack h
    cases first
    obtain ⟨n,found,h⟩ := unpack h
    obtain ⟨_,ok,eq⟩ := unpack h
    cases eq
    obtain ⟨value,reads⟩ := observed_counter again j.newline s
    cases Option.some.inj (found.symm.trans value)
    exact ⟨rfl,found,reads,guarded ok⟩
  · rintro ⟨eq,found,_,ok⟩
    cases eq
    refine repack rfl (repack found (repack (x := ()) ?_ rfl))
    unfold guard
    rw [ite_eq_left ok]
    rfl

def series (again : Bool) : List Job → State → Option State
  | [],s => some s
  | j::js,s => do series again js (← row again j s)

inductive History (again : Bool) : List Job → State → State → Prop where
  | done : History again [] s s
  | more {j : Job} :
    run again j.site j.newline s = some (.normal (some .undef),t) →
    current again t = some (sample j.newline) →
    t.reads = s.reads →
    agrees (sample j.newline) j.expected = true →
    History again js t u → History again (j::js) s u

theorem series_iff {again js s u} : series again js s = some u ↔ History again js s u := by
  induction js generalizing s with
  | nil =>
    constructor
    · intro hit;cases hit;exact .done
    · intro hit;cases hit;rfl
  | cons j js ih =>
    constructor
    · intro hit
      obtain ⟨_,run,rest⟩ := unpack hit
      obtain ⟨ran,read,same,ok⟩ := one.mp run
      exact .more ran read same ok (ih.mp rest)
    · intro hit
      cases hit with
      | more ran read same ok rest =>
        exact repack (one.mpr ⟨ran,read,same,ok⟩) (ih.mpr rest)

theorem History.no_reads {again js s u} (trace : History again js s u) : u.reads = s.reads := by
  induction trace with
  | done => rfl
  | more _ _ same _ _ ih => exact ih.trans same

def check (p : Program) : Bool :=
  decide (p.jobs.length = 4) && (series p.again p.jobs {}).isSome

def Observed (p : Program) : Prop :=
  p.jobs.length = 4 ∧ ∃ t, History p.again p.jobs {} t ∧ t.reads = 0

theorem check_iff {p} : check p = true ↔ Observed p := by
  unfold check Observed
  rw [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨size,ok⟩
    cases hit : series p.again p.jobs {} with
    | none => rw [hit] at ok;cases ok
    | some t =>
      have h := series_iff.mp hit
      exact ⟨size,t,h,h.no_reads⟩
  · rintro ⟨size,t,h,_⟩
    exact ⟨size,by rw [series_iff.mpr h];rfl⟩

end JsProof.Test262.JumpLine
