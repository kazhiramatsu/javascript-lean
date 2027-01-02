import FlowClassCollectorAssert

/-! Allocate the matcher, the mutable log and the independent expected array before the first invocation. -/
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

def beginLoop (p : Program) : Code Loop :=
  (RegExpArray.ArrayFlow.create p.source).bind fun c =>
    (allocate (Arrays.build (some 1) 0 [])).bind fun i =>
      .done ⟨c,⟨i,fn⟩,p.input,p.bound⟩

def makeExpected (p : Program) : Code ObjectId :=
  fetch (Arrays.literal (some 1) (entries p)) allocate

theorem begin_effect (p) : effect (beginLoop p) initial = some (start p) := by
  rw [beginLoop,sequence,RegExpArray.ArrayFlow.create_effect,start]
  rcases RegExpCursor.create p.source initial with ⟨_,_⟩
  rfl

theorem begin_iff :
    Runs machine (beginLoop p) initial q h ↔ q = (start p).1 ∧ h = (start p).2 := by
  rw [Flow.Linear.runs_iff,begin_effect,Option.some.injEq]
  exact ⟨fun eq => by rw [eq]; exact ⟨rfl,rfl⟩,fun ⟨a,b⟩ => by rw [a,b]⟩

theorem prepare_effect (p) : effect (makeExpected p) (start p).2 = prepare p := by
  rw [makeExpected,Flow.Linear.lookup,prepare]
  cases Arrays.literal (some 1) (entries p) <;> rfl

theorem prepare_iff : Runs machine (makeExpected p) (start p).2 i h ↔ Prepared p i h := by
  rw [Flow.Linear.runs_iff,prepare_effect]
  refine ⟨prepared,?_⟩
  rintro ⟨o,made,alloc,_⟩
  rw [prepare,made]
  exact congrArg some alloc

theorem safe_size (ok : Prepared p i h) : p.expected.length ≤ 2^53 := by
  obtain ⟨o,made,_⟩ := ok
  rw [Arrays.literal] at made
  split at made
  next small =>
    rw [entries,List.length_map] at small
    exact Nat.le_trans small (by decide)
  next => cases made

end JsProof.Test262.RegExpCollect.CollectionFlow
