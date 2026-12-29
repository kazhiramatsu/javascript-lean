import Test262AtomicRevalidateConvert

/-!
Profile for the 2027 draft. The seven assertions for each of eight constructors include zero-index and one-index revalidation. The final fixed and auto views alias the same element. The successful second operation reads the state left by the first. The published edition difference is a gate-level result only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRevalidate
open Objects.TypedArrays (Element View Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)
open AtomicCell (Step Call Log)
open TypedArrayResize (format reallocate ZeroBlock)
open TypedArrayStates (bufferId)
open TypedArraySetup (Extent)

def constructors : List Element := AtomicAccess.signedUnsigned ++ [.bigInt64,.bigUint64]

inductive Assertion where
  | resizable | throws (error : Fault) | count (n : Nat)
  deriving Repr, DecidableEq

def Stage.assertions (q : Stage) : List Assertion :=
  match q.expected with
  | .error fault => [.throws fault,.count 1]
  | .proceed => []

def assertions := Assertion.resizable :: stages.flatMap Stage.assertions

def visits := constructors.flatMap fun e => assertions.map (Prod.mk e)

theorem roster :
    constructors.length = 8 ∧ visits.length = 56 ∧
      assertions = [.resizable,.throws .typeError,.count 1,.throws .rangeError,.count 1,
        .throws .rangeError,.count 1] := ⟨rfl,rfl,rfl⟩

def pair (step : Step) : List Call := [⟨step,.discard⟩,⟨step,.discard⟩]

def Program.trial (p : Program) (e : Element) : Bool :=
  AtomicCell.lane e &&
  match p.operation e with
  | none => false
  | some step => (AtomicCell.execute (format e) (pair step) 0).isSome

structure Handles (p : Program) (e : Element) : Prop where
  kind : AtomicCell.lane e = true
  success : ∃ step log, p.operation e = some step ∧ AtomicCell.Executes (format e) (pair step) 0 log

theorem trial_iff : Program.trial p e = true ↔ Handles p e := by
  rw [Program.trial,Bool.and_eq_true]
  constructor
  · rintro ⟨kind,ok⟩
    cases selected : p.operation e with
    | none => rw [selected] at ok;cases ok
    | some step =>
      rw [selected] at ok
      dsimp only at ok
      cases ran : AtomicCell.execute (format e) (pair step) 0 with
      | none => rw [ran] at ok;cases ok
      | some log => exact ⟨kind,step,log,selected,AtomicCell.execute_iff.mp ran⟩
  · rintro ⟨kind,step,log,selected,exec⟩
    refine ⟨kind,?_⟩
    rw [selected]
    dsimp only
    rw [AtomicCell.execute_iff.mpr exec]
    rfl

structure Checked (p : Program) (e : Element) (step : Step) (log : Log) : Prop where
  operands : p.operation e = some step
  probes : ∀ q n, p.probe .draft q e n =
    some ⟨q.location e,step,q.expected,⟨q.resized e.bytes,n+1⟩⟩
  fits : ∀ q : Stage, q.expected = .proceed →
    (q.view e).Fits (q.after e.bytes) ∧ q.address e.bytes + e.bytes ≤ q.after e.bytes
  slots : ∀ little, (Stage.restoreFixed.location e).offset = (span e little).start ∧
    (Stage.restoreAuto.location e).offset = (span e little).start
  actual : log.records.map AtomicCell.Record.call = pair step
  updates : ∀ little h, AtomicCell.Serial (format e) (span e little) log.records
    (restored e h) (AtomicCell.commit (span e little) log.records (restored e h)) ∧
    (span e little).read (AtomicCell.commit (span e little) log.records (restored e h)) = log.final

theorem Handles.checked (ok : Handles p e) : ∃ step log, Checked p e step log := by
  obtain ⟨step,log,selected,exec⟩ := ok.success
  refine ⟨step,log,selected,stage_success ok.kind selected,?_,?_,exec.sequence,?_⟩
  · intro q proceed
    have good := draft_iff.mp ((q.outcome e).trans proceed)
    have name : (q.view e).element = e := (q.bounds e).2.2.1
    rw [name] at good
    exact good
  · intro little
    have eq := same_slot e little
    exact ⟨eq.1,eq.2.1⟩
  · intro little h
    exact exec.realized (same_slot e little).2.2.2 (clean_slot e little h)

theorem Checked.frame (ok : Checked p e step log) (little : Bool) (h : Bytes)
    (apart : (span e little).Apart b) :
    b.read (AtomicCell.commit (span e little) log.records (restored e h)) =
      b.read (restored e h) := (ok.updates little h).1.frame apart

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.shape && constructors.all p.trial then some visits.length else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  form : p.shape = true
  each : ∀ e ∈ constructors, Handles p e
  count : n = visits.length

theorem run_iff : run strict p = some last ↔ Runs strict p last := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next good =>
      obtain ⟨shape,all⟩ := (Bool.and_eq_true _ _).mp good
      refine ⟨shape,?_,(Option.some.inj ok).symm⟩
      exact fun _ mem => trial_iff.mp ((Values.checked_all _ _).mp all _ mem)
    · cases ok
  · intro ok
    have all := (Values.checked_all p.trial constructors).mpr fun e mem =>
      trial_iff.mpr (ok.each e mem)
    rw [ok.form,all,ok.count]
    rfl

theorem Runs.edition (ok : Runs strict p last) :
    ∃ step, p.probe .published .second .int32 0 = some ⟨Stage.second.location .int32,
      step,.proceed,⟨Stage.second.resized 4,1⟩⟩ ∧
      p.probe .draft .second .int32 0 = some ⟨Stage.second.location .int32,step,.error .rangeError,
      ⟨Stage.second.resized 4,1⟩⟩ ∧ 7 < 4 + (4:Nat) := by
  have handled := ok.each .int32 (.head _)
  obtain ⟨step,_,selected,_⟩ := handled.success
  exact ⟨step,published_gap handled.kind selected (by decide)⟩

end JsProof.Test262.AtomicRevalidate
