import FlowClassRegExpContextCall

/-! Literal allocation also records the receiver's original flags. This
    table is independent of the locally scoped matching modes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpContext.ContextFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpCursor.CursorFlow (ArrayResult methods models committed)
open RegExpCursor (Method)
open RegExpSteps (ops)
open RegExpMatch.AccessFlow (check_effect)
open RegExpLiteral.LiteralFlow (FreshArray observeValue observe_effect observe_iff)
open Flow.PatternActions (text text_iff localFlags local_iff)
open Objects.RegExpContext (Rule)
open RegExpCore (AnswerId)
open StringFlags (Realm)
open Flow.Linear (Cell)
abbrev Plan := Flow.Linear.Code Realm

def heapCell : Cell Realm World where
  get := Realm.heap
  put r h := {r with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def remember (i : ObjectId) (flags : Text) : Plan ObjectId :=
  emit fun r => (i,{r with scope.slots := (i,flags) :: r.scope.slots})

def allocate (flags : Text) : Plan ObjectId :=
  (heapCell.embed (StringScripts.StringFlow.allocate StringFlags.literal)).bind fun i =>
    remember i flags

theorem allocate_effect (flags r) : effect (allocate flags) r = some (StringFlags.create r flags) := by
  rw [allocate,sequence,Cell.embedded]
  rfl

def call (p : Program) (i : ObjectId) : Code Unit :=
  (run p.source.rule i p.call.method p.call.input).bind fun
    | .normal a => observeValue (project p.call.method a) p.call.goal
    | _ => .blocked "abrupt matcher outcome"

theorem call_effect (p i h) : effect (call p i) h = (evaluate p i h).map receipt := by
  rw [call,evaluate]
  apply Flow.Linear.Gate.value (run_effect _ _ _ _ h)
  intro result t
  cases result
  · exact observe_effect ..
  · rfl
  · rfl

theorem call_iff {p i h u} :
    Runs machine (call p i) h () u ↔ Checked p i h u := by
  refine ⟨fun run => checked ((Flow.Linear.Commands.exact_run (call_effect ..)).mp run),?_⟩
  rintro ⟨a,t,hit,seen⟩
  exact Flow.Runs.bind_iff.mpr
    ⟨.normal a,t,run_iff.mpr hit,(observe_iff (projected hit)).mpr seen⟩

def program (p : Program) : Plan Unit :=
  (allocate p.source.flags).bind fun i => heapCell.embed (call p i)

def Trace (p : Program) (u : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) ⟨initial,{}⟩)
    (Flow.VM.start (.done ()) u)

theorem trace_result {p u} : Trace p u ↔
    evaluate p (start p).1 (start p).2.heap = some u.heap ∧ u.scope = (start p).2.scope := by
  rw [Trace,Flow.Linear.trace_iff,program,sequence,allocate_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [Cell.embedded,call_effect]
  change ((evaluate p (start p).1 (start p).2.heap).map receipt).map
    (fun r => (r.1,heapCell.put (start p).2 r.2)) = some ((),u) ↔ _
  cases evaluate p (start p).1 (start p).2.heap
  · exact ⟨fun no => (by cases no),fun no => by cases no.1⟩
  constructor
  · intro hit
    cases hit
    exact ⟨rfl,rfl⟩
  · rintro ⟨eq,scope⟩
    cases u
    cases eq
    dsimp only at scope
    cases scope
    rfl

end JsProof.Test262.RegExpContext.ContextFlow
