import Test262ArrayAtRealm

/-!
Compare the real completion, including TypeError. No failed reduction
or missing conversion doubles as an exception. A borrowed method with
a nullish receiver stops before any observation of length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (array value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open Assignments (ascii)

def Check.answer (c : Check) : Objects.Completion V :=
  match c.want with
  | none => .typeError
  | some v => .normal (.primitive v)

def runOne (hook : Option Hook) (h : Memory) (c : Check) : Option Memory := do
  guard (checkedField h source atKey (.object methodId))
  let (answer,t) ← ArrayRange.At.run (ops hook) h (.object source) c.argument.raw
  guard (decide (answer = c.answer))
  return t

def Observed (hook : Option Hook) (h : Memory) (c : Check) (t : Memory) :=
  checkedField h source atKey (.object methodId) = true ∧
    ArrayRange.At.Reached (ops hook) h (.object source) c.argument.raw (c.answer,t)

def nullish (d : Datum) := decide (d = .undef ∨ d = .null)

def Early (h : Memory) (d : Datum) :=
  (d = .undef ∨ d = .null) ∧
    ArrayRange.At.Reached (ops none) h (.primitive d) .undef (.typeError,h)

def ready (h : Memory) (kind : Text) :=
  ArrayEdge.resolved h "at" methodId && decide (kind = ascii "function")

def observed (h : Memory) (count : Option Nat) :=
  match count with
  | none => true
  | some n => checkedField h global countKey (num n)

def Program.run (p : Program) : Option Memory := do
  match p.body with
  | .calls setup items tests count =>
    let h := start items setup
    guard (ready h p.kind && decide (items.length ≤ Arrays.maxLength))
    let t ← ArrayIncludes.run (runOne setup) h tests
    guard (observed t count)
    return t
  | .borrowed receivers =>
    let h := start [] none
    guard (ready h p.kind && receivers.all nullish)
    return h

def Complete (p : Program) (t : Memory) :=
  match p.body with
  | .calls setup items tests count =>
    let h := start items setup
    ready h p.kind = true ∧ items.length ≤ Arrays.maxLength ∧
      ArrayIncludes.Sequence (Observed setup) h tests t ∧ observed t count = true
  | .borrowed receivers =>
    let h := start [] none
    ready h p.kind = true ∧ (∀ d, d ∈ receivers → Early h d) ∧ t = h

variable {hook : Option Hook} {h t : Memory} {c : Check}

theorem one_iff : runOne hook h c = some t ↔ Observed hook h c t := by
  unfold Observed
  rw [← ArrayRange.At.run_iff]
  constructor
  · intro ok
    obtain ⟨_,access,rest⟩ := unpack ok
    obtain ⟨⟨_,_⟩,step,rest⟩ := unpack rest
    obtain ⟨_,eq,last⟩ := unpack rest
    cases last
    cases of_decide_eq_true (guarded eq)
    exact ⟨guarded access,step⟩
  · rintro ⟨access,step⟩
    exact repack (GeneratorMeta.entrust access) (repack step
      (repack (GeneratorMeta.entrust (decide_eq_true rfl)) rfl))

theorem early_iff {d : Datum} : nullish d = true ↔ Early h d := by
  rw [nullish,decide_eq_true_iff]
  constructor
  · intro ok
    refine ⟨ok,?_⟩
    rcases ok with rfl|rfl <;> exact .typeError rfl
  · exact And.left

theorem all_early {xs : List Datum} :
    xs.all nullish = true ↔ ∀ d, d ∈ xs → Early h d := by
  rw [Values.checked_all nullish xs]
  exact ⟨fun ok d hit => early_iff.mp (ok d hit),fun ok d hit => early_iff.mpr (ok d hit)⟩

theorem run_iff {p : Program} : p.run = some t ↔ Complete p t := by
  rcases p with ⟨kind,body⟩
  cases body with
  | calls setup items tests count =>
    constructor
    · intro ok
      obtain ⟨_,check,rest⟩ := unpack ok
      obtain ⟨_,steps,rest⟩ := unpack rest
      obtain ⟨_,read,last⟩ := unpack rest
      cases last
      obtain ⟨access,fit⟩ := Bool.and_eq_true_iff.mp (guarded check)
      exact ⟨access,of_decide_eq_true fit,(ArrayIncludes.sequence_iff one_iff).mp steps,guarded read⟩
    · rintro ⟨access,fit,steps,read⟩
      exact repack (GeneratorMeta.entrust (Bool.and_eq_true_iff.mpr ⟨access,decide_eq_true fit⟩))
        (repack ((ArrayIncludes.sequence_iff one_iff).mpr steps)
          (repack (GeneratorMeta.entrust read) rfl))
  | borrowed receivers =>
    constructor
    · intro ok
      obtain ⟨_,check,last⟩ := unpack ok
      obtain ⟨access,tested⟩ := Bool.and_eq_true_iff.mp (guarded check)
      exact ⟨access,all_early.mp tested,(Option.some.inj last).symm⟩
    · rintro ⟨access,tested,rfl⟩
      exact repack (GeneratorMeta.entrust (Bool.and_eq_true_iff.mpr
        ⟨access,all_early.mpr tested⟩)) rfl
end JsProof.Test262.ArrayAt
