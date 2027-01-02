import FlowClassCollectorPrepare

/-! Connect preparation, each iteration and the assertion loop through the same log and heap. Retain the two different kinds of exit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Flow.PostSchedule (schedule)
open Objects.Assign (indexKey lengthKey)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpMatch.AccessFlow (checked check_effect load load_effect)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpMatchOrder.OrderFlow (logEntry log_iff)
open RegExpCursor.CursorFlow (request request_iff request_effect)
open RegExpArray (Pair guardAt)
open RegExpExecArguments (read Saw)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff compareAt compare_effect compared_iff)
open Objects.PostTest (Action)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text} {pair : Pair}

def program (bounded : Bool) (p : Program) (n : Nat) : Code Exit :=
  (beginLoop p).bind fun q =>
  (makeExpected p).bind fun i =>
  (loop bounded q n).bind fun why =>
  (assertLog ⟨i,q.log.id⟩ p.expected.length).bind fun _ => .done why

def Trace (bounded : Bool) (p : Program) (n : Nat) (why : Exit) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program bounded p n) initial)
    (Flow.VM.start (.done why) t)

theorem trace_iff {bounded} : Trace bounded p n why t ↔
    ∃ i h, Prepared p i h ∧ Runs machine (loop bounded (start p).1 n) h why t ∧
    Observed t ⟨i,(start p).1.log.id⟩ p.expected.length := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,init,work⟩
    obtain ⟨rfl,rfl⟩ := begin_iff.mp init
    obtain ⟨i,h,setup,rest⟩ := Runs.bind_iff.mp work
    have ready := prepare_iff.mp setup
    obtain ⟨_,_,ran,after⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,_,seen,done⟩ := Runs.bind_iff.mp after
    obtain ⟨observed,rfl⟩ := (assert_iff (safe_size ready)).mp seen
    cases done
    exact ⟨i,h,ready,ran,observed⟩
  rintro ⟨i,h,ready,ran,seen⟩
  exact ⟨_,_,begin_iff.mpr ⟨rfl,rfl⟩,
    Runs.bind_iff.mpr ⟨i,h,prepare_iff.mpr ready,
      Runs.bind_iff.mpr ⟨why,t,ran,Runs.bind_iff.mpr
        ⟨(),t,(assert_iff (safe_size ready)).mpr ⟨seen,rfl⟩,.done⟩⟩⟩⟩

theorem lifted (run : Trace true p n why t) : Trace false p n why t := by
  obtain ⟨i,h,prepared,steps,seen⟩ := trace_iff.mp run
  exact trace_iff.mpr ⟨i,h,prepared,bounded steps,seen⟩

theorem unique {m other left right} (one : Trace left p n why t) (two : Trace right p m other u) :
    why = other ∧ t = u := by
  have lower : ∀ {g p n why t}, Trace g p n why t → Trace false p n why t := by
    intro g p n why t h
    cases g with
    | false => exact h
    | true => exact lifted h
  obtain ⟨i,h,first,steps,_⟩ := trace_iff.mp (lower one)
  obtain ⟨j,z,second,more,_⟩ := trace_iff.mp (lower two)
  have eq := (Flow.Linear.runs_iff.mp (prepare_iff.mpr first)).symm.trans
    (Flow.Linear.runs_iff.mp (prepare_iff.mpr second))
  cases eq
  exact Flow.PostSchedule.unique steps more

end JsProof.Test262.RegExpCollect.CollectionFlow
