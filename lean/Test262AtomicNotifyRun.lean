import Test262AtomicNotifyCount
import Test262Assert

/-!
Fixed shared Int32Array at offset and index zero. The original Script
never exposes the backing block to another agent. The frame property also
holds when other locations have unrelated waiters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicNotify
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open Objects.ArraySearch (truncate)

open AtomicAccess (access)
open Objects (Value)

def input : Layout := ⟨false,true,4⟩

def index : AtomicAccess.Request Unit := fun s => (AtomicAccess.numberIndex .posZero,s)

theorem validated :
    input.fixed.record.length = some 4 ∧
    access .notify input.target index () = (.ok ⟨input.fixed.record,0,0⟩,()) := ⟨rfl,rfl⟩

structure Probe where
  argument : Argument
  expected : Nat
  deriving Lean.ToExpr, Repr

def Probe.check (p : Probe) :=
  match convert p.argument with
  | none => false
  | some (c,_) => Harness.same (.number (.ofNat (select c []).removed.length))
      (.number (.ofNat p.expected))

def Probe.Checked (p : Probe) :=
  ∃ c log, convert p.argument = some (c,log) ∧
    (.ofNat 0 : Number) = .ofNat p.expected

theorem checked_iff {p : Probe} : p.check = true ↔ p.Checked := by
  obtain ⟨c,log,ok⟩ := convert_total p.argument
  rw [Probe.check,ok]
  change Harness.same _ _ = true ↔ _
  rw [Harness.same_iff,empty]
  constructor
  · intro equal
    exact ⟨c,log,ok,Values.Datum.number.inj equal⟩
  · rintro ⟨_,_,_,equal⟩
    exact congrArg Values.Datum.number equal

theorem Probe.Checked.action {p : Probe} (ok : p.Checked)
    (caller key : Nat) (s : State S) (absent : s.waiting key = []) :
    ∃ c log, convert p.argument = some (c,log) ∧
      let (n,t) := notify caller key c s
      n = 0 ∧ Number.ofNat n = Number.ofNat p.expected ∧
      t.extra = s.extra ∧ t.events = s.events ∧ ∀ k, t.waiting k = s.waiting k := by
  obtain ⟨c,log,conversion,same⟩ := ok
  obtain ⟨n,rest⟩ := vacant caller key c s absent
  exact ⟨c,log,conversion,n,(congrArg Number.ofNat n).trans same,rest⟩

inductive Program where
  | boundary (calls : List Probe)
  | helper (body : Probe)
  deriving Lean.ToExpr, Repr

def Program.nan : Program → Bool
  | .boundary _ => false
  | .helper _ => true

/-- The authenticated harness provides nine Number values. At this level
each is the same NaN irrespective of the host NaN payload bits. -/
def Program.entries : Program → List Probe
  | .boundary calls => calls
  | .helper body => List.replicate 9 body

def run (_strict : Bool) (p : Program) : Option Nat :=
  if !p.entries.isEmpty && p.entries.all Probe.check then some p.entries.length else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  used : p.entries.isEmpty = false
  checked : ∀ c ∈ p.entries, c.Checked
  count : n = p.entries.length

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next both =>
      rw [Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at both
      exact ⟨both.1,fun c mem => checked_iff.mp (both.2 c mem),(Option.some.inj ok).symm⟩
    next => cases ok
  · intro ok
    have all : p.entries.all Probe.check = true :=
      (Values.checked_all _ _).mpr (fun c mem => checked_iff.mpr (ok.checked c mem))
    rw [all,ok.used,ok.count]
    rfl

inductive Trace (caller key : Nat) : State S → List Probe → State S → Prop where
  | nil : Trace caller key s [] s
  | cons : convert p.argument = some (c,log) →
      notify caller key c s = (0,t) →
      Number.ofNat 0 = Number.ofNat p.expected →
      Trace caller key t ps final → Trace caller key s (p::ps) final

theorem series {ps : List Probe} (checks : ∀ p ∈ ps, p.Checked)
    (caller key : Nat) (s : State S) (absent : s.waiting key = []) :
    ∃ t, Trace caller key s ps t ∧ t.extra = s.extra ∧ t.events = s.events ∧
      ∀ k, t.waiting k = s.waiting k := by
  induction ps generalizing s with
  | nil => exact ⟨s,.nil,rfl,rfl,fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨c,log,converted,last⟩ := (checks _ (.head _)).action caller key s absent
    obtain ⟨n,t,e⟩ : ∃ n t, notify caller key c s = (n,t) := ⟨_,_,rfl⟩
    rw [e] at last
    obtain ⟨zero,expected,extra,events,waiters⟩ := last
    change n = 0 at zero
    subst n
    obtain ⟨k,trace,same1,same2,same3⟩ :=
      ih (fun q member => checks q (.tail p member)) t ((waiters _).trans absent)
    exact ⟨k,.cons converted e expected trace,same1.trans extra,same2.trans events,
      fun i => (same3 i).trans (waiters i)⟩

end JsProof.Test262.AtomicNotify
