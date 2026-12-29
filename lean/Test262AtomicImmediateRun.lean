import Test262AtomicImmediateMemory

/-!
A passing Script observes all of the queries. Each starts and ends with
the initialized shared block, including repeated timeout conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicImmediate
open Objects.TypedArrays (Element Fixed Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar)

structure Probe where
  query : Query
  pair : Option Bool
  expected : Answer
  deriving Lean.ToExpr, Repr

def Probe.enabled (p : Probe) : Bool :=
  match p.pair with
  | none => true
  | some expected => decide (false = expected)

def Probe.count (p : Probe) := if p.pair.isSome then 2 else 1

def Probe.accepts (env : Environment) (p : Probe) :=
  p.enabled && match respond env 0 p.query with
    | some result => decide (result.answer.string = p.expected.string)
    | none => false

def Probe.Checked (env : Environment) (p : Probe) :=
  p.enabled = true ∧
    ∃ r, Responds env 0 p.query r ∧ r.answer.string = p.expected.string

theorem accept_iff : Probe.accepts env p = true ↔ Probe.Checked env p := by
  rw [Probe.accepts,Bool.and_eq_true]
  constructor
  · rintro ⟨enabled,valid⟩
    cases found : respond env 0 p.query with
    | none => rw [found] at valid; cases valid
    | some r =>
      rw [found] at valid
      exact ⟨enabled,r,respond_iff.mp found,of_decide_eq_true valid⟩
  · rintro ⟨enabled,r,ok,equal⟩
    rw [respond_iff.mpr ok]
    exact ⟨enabled,decide_eq_true equal⟩

theorem Probe.Checked.pair_matches (ok : Probe.Checked env p) (pair : p.pair = some b) :
    b = false := by
  have valid := ok.1
  rw [Probe.enabled,pair] at valid
  exact (of_decide_eq_true valid).symm

def Good (env : Environment) (ps : List Probe) := ∀ p ∈ ps, Probe.Checked env p

theorem good_iff : ps.all (Probe.accepts env) = true ↔ Good env ps := by
  rw [Values.checked_all]
  exact ⟨fun all p mem => accept_iff.mp (all p mem),
    fun ok p mem => accept_iff.mpr (ok p mem)⟩

theorem Good.bytes {env ps} (ok : Good env ps) (little : Bool) :
    AtomicCell.Serial (fmt env.layout) (area env.layout little)
      (ps.map fun _ => inspected env.layout 0) zeros zeros := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    have tail : Good env ps := fun q mem => ok q (.tail p mem)
    have first := ok p (.head _)
    obtain ⟨_,r,response,_⟩ := first
    have seen := response.empty_block little
    cases seen with
    | cons read checked _ => exact .cons read checked (ih tail)

structure Program where
  env : Environment
  probes : List Probe
  deriving Lean.ToExpr, Repr

/-- Initial typeof assertion plus all direct or destructuring assertions. -/
def Program.total (p : Program) := 1 + (p.probes.map Probe.count).sum

def run (_strict : Bool) (p : Program) : Option Nat :=
  if !p.probes.isEmpty && p.probes.all (Probe.accepts p.env) then some p.total else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  present : p.probes.isEmpty = false
  checks : Good p.env p.probes
  count : n = p.total

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next tests =>
      obtain ⟨used,valid⟩ := (Bool.and_eq_true _ _).mp tests
      exact ⟨Bool.not_eq_true' _ |>.mp used,good_iff.mp valid,(Option.some.inj ok).symm⟩
    next => cases ok
  · intro ok
    rw [ok.present,good_iff.mpr ok.checks,ok.count]
    rfl

end JsProof.Test262.AtomicImmediate
