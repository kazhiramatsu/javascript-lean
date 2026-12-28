import Test262IteratorGuardOperation

/-!
Two precisely classified disagreements are admitted only for a
finite limit greater than Number.MAX_SAFE_INTEGER evaluated as MAX + 1.
The comparison retains both the actual returned completion and the
post-invocation heap. Unsupported observations have no check result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Callback)
open Iteration.Guard (Edition Need)
open IteratorPlan (staticRead iterProto hidden)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)

inductive Issue where
  | returned
  | getter
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Verdict where
  | pass
  | fails (why : Issue)
  deriving Repr, Lean.ToExpr, DecidableEq

def exact (out : End) (expect : Option String) : Bool :=
  match out.1,expect with
  | .normal _,none => true
  | .typeError,some x => x == "TypeError"
  | .throwValue (.object i),some x =>
    match out.2.extra.errors.lookup x with
    | none => false
    | some id => decide (staticRead out.2 i (key "constructor") = some (.object id))
  | _,_ => false

def Request.large (r : Request) : Bool :=
  match r.arg with
  | some (.term (.maximum true)) | some (.coercible (.log _ (.maximum true))) =>
    decide (need r.method = .limit)
  | _ => false

def diagnose (r : Request) (expected : Option String) (out : End) : Option Verdict := do
  if exact out expected then return .pass
  guard (decide (expected = some "RangeError") && r.large)
  if exact out none then return .fails .returned
  if exact out (some "Test262Error") then return .fails .getter
  none

def Issue.actual : Issue → Option String
  | .returned => none
  | .getter => some "Test262Error"

theorem match_iff {r expected out} :
    diagnose r expected out = some .pass ↔ exact out expected = true := by
  constructor
  · intro ok
    rw [diagnose] at ok
    split at ok
    · assumption
    · obtain ⟨_,_,rest⟩ := unpack ok
      split at rest
      · cases rest
      · split at rest <;> cases rest
  · intro ok
    rw [diagnose,ok];rfl

theorem mismatch {r expected out why}
    (bad : diagnose r expected out = some (.fails why)) :
    exact out expected = false ∧ expected = some "RangeError" ∧ r.large = true ∧
    exact out why.actual = true := by
  rw [diagnose] at bad
  split at bad
  · cases bad
  next wrong =>
    obtain ⟨_,guarded',rest⟩ := unpack bad
    obtain ⟨exp,large⟩ := Bool.and_eq_true_iff.mp (guarded guarded')
    refine ⟨Bool.eq_false_iff.mpr wrong,of_decide_eq_true exp,large,?_⟩
    split at rest
    next yes => cases rest; exact yes
    next =>
      split at rest
      next yes => cases rest; exact yes
      · cases rest

theorem returned_normally {r expected out}
    (bad : diagnose r expected out = some (.fails .returned)) : out.1 = .normal () := by
  have ok := (mismatch bad).2.2.2
  obtain ⟨c,t⟩ := out
  cases c with
  | normal => rfl
  | typeError => cases ok
  | throwValue v => cases v <;> cases ok

theorem observed_getter {r expected out}
    (bad : diagnose r expected out = some (.fails .getter)) :
    ∃ id fn, out.1 = .throwValue (.object id) ∧
      out.2.extra.errors.lookup "Test262Error" = some fn ∧
      Get call out.2 id (key "constructor") (.object id) out.2.nodes.length (.normal (.object fn),out.2) := by
  have ok := (mismatch bad).2.2.2
  obtain ⟨c,t⟩ := out
  cases c with
  | normal | typeError => cases ok
  | throwValue v =>
    cases v with
    | primitive | symbol => cases ok
    | object id =>
      change (match t.extra.errors.lookup "Test262Error" with
        | none => false
        | some fn => decide (staticRead t id (key "constructor") = some (.object fn))) = true at ok
      split at ok
      · cases ok
      next fn looked => exact ⟨id,fn,rfl,looked,IteratorPlan.static_get (of_decide_eq_true ok) call⟩

def command (ed : Edition) (s : State) : Cmd → Option (Verdict × State)
  | .check r e => do
    let out ← execute ed s r
    let v ← diagnose r e out
    return (v,{s with heap := out.2})
  | c => do return (.pass,← simple s c)

def Step (ed : Edition) (s : State) (v : Verdict) (z : State) : Cmd → Prop
  | .check r e => ∃ out, Executed ed s r out ∧ diagnose r e out = some v ∧ z = {s with heap := out.2}
  | c => v = .pass ∧ simple s c = some z

theorem simple_iff {s c v z} :
    (do return (Verdict.pass,← simple s c)) = some (v,z) ↔ v = .pass ∧ simple s c = some z := by
  constructor
  · intro ok; obtain ⟨_,eval,eq⟩ := unpack ok; cases eq; exact ⟨rfl,eval⟩
  · rintro ⟨rfl,eq⟩;exact repack eq rfl

theorem command_iff {ed s c v z} : command ed s c = some (v,z) ↔ Step ed s v z c := by
  cases c <;> try exact simple_iff
  constructor
  · intro ok
    obtain ⟨out,op,rest⟩ := unpack ok
    obtain ⟨_,valid,eq⟩ := unpack rest
    cases eq
    exact ⟨_,execute_iff.mp op,valid,rfl⟩
  · rintro ⟨_,op,valid,rfl⟩
    exact repack (execute_iff.mpr op) (repack valid rfl)
end JsProof.Test262.IteratorGuard
