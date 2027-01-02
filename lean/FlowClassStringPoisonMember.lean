import FlowClassStringPoisonObserve

/-! Each property initializer can allocate a distinct object, getter,
    throwing method or symbol. Commit it only after that initialization.
    Reject duplicate keys before evaluating a second initializer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPoison.PoisonFlow
open Objects
open Values (Text)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open StringScripts (State World Expected proto)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open StringFlags.FlagFlow (definePlan define_plan_iff allocation expect expect_iff)
open RegExpClosures.ClosureFlow (fetch_iff)

def member : Member → ProgramCode Descriptor
  | .datum d => .done (.fresh (.primitive d))
  | .symbol => .read fun s =>
    let h := s.heap
    .write (s.put {h with extra.issued := h.extra.issued + 1}) (.done (.fresh (.symbol (13+h.extra.issued))))
  | .empty => (heap.embed (allocate (proto 0))).bind fun i => .done (.fresh (.object i))
  | .get g => (heap.embed (allocate {})).bind fun i => .read fun s =>
    .write {s with realm.scope.callbacks := (i,g) :: s.realm.scope.callbacks}
      (.done (.accessor (some i) none true true))
  | .error => (heap.embed StringFlags.FlagFlow.throwingPlan).bind fun i => .done (.fresh (.object i))
  | .blocked tick text => (heap.embed (allocate {})).bind fun i => .read fun s =>
    .write {s with handlers := (i,⟨tick,text⟩) :: s.handlers} (.done (.fresh (.object i)))

theorem member_iff {s v d t} :
    Flow.Runs machine (member v) s d t ↔ field s v = (d,t) := by
  have same : effect (member v) s = some (field s v) := by cases v <;> rfl
  rw [Flow.Linear.runs_iff,same,Option.some.injEq]

def entries (i : ObjectId) : Entries → ProgramCode Unit
  | [] => .done ()
  | (k,v) :: xs => .read fun s => fetch (s.heap.node i) fun o =>
    (expectTrue (decide (o.own k = none))).bind fun _ =>
    (member v).bind fun d => .read fun t =>
      .write (t.put (t.heap.setNode i (o.put k d))) (entries i xs)

theorem entries_iff {i xs x u} :
    Flow.Runs machine (entries i xs) x () u ↔ Built i xs x u := by
  induction xs generalizing x with
  | nil => exact ⟨fun done => by cases done; exact .nil,fun ok => by cases ok; exact .done⟩
  | cons kv rest ih =>
    obtain ⟨k,v⟩ := kv
    rw [entries,Flow.Runs.read_iff,fetch_iff]
    constructor
    · rintro ⟨o,seen,next⟩
      obtain ⟨_,_,guarded,remaining⟩ := Flow.Runs.bind_iff.mp next
      obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp guarded
      obtain ⟨d,t,got,put⟩ := Flow.Runs.bind_iff.mp remaining
      exact .cons seen (of_decide_eq_true yes) (member_iff.mp got)
        (ih.mp (Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp put)))
    intro built
    cases built with
    | cons seen no got tail =>
      exact ⟨_,seen,.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true no,rfl⟩)
        (.bind (member_iff.mpr got) (Flow.Runs.read_iff.mpr (Flow.Runs.write_iff.mpr (ih.mpr tail))))⟩

end JsProof.Test262.StringPoison.PoisonFlow
