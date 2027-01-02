import FlowClassRegExpClosureEngine

/-! Literals may allocate methods and combine getter and setter definitions for one key. Install each descriptor in the heap left by its closure allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving changed)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (load load_effect path path_effect resolves assign assign_effect assigned)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpProtocol.ProtocolFlow (observe observe_iff)
open RegExpArray.ArrayFlow (create_effect)
open RegExpIterator (functionPrototype)
open Values (Datum Text)

abbrev ScriptCode := Flow.Linear.Code Frame

def heap : Flow.Linear.Cell Frame World where
  get := Frame.heap
  put x t := {x with heap := t}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def function (b : Body) : ScriptCode ObjectId :=
  (heap.embed (allocate (proto functionPrototype))).bind fun i => .read fun x =>
    .write {x with methods := (i,b) :: x.methods} (.done i)

theorem function_effect (b x) : effect (function b) x = some (x.allocate b) := rfl

theorem allocates {x b i t} (ok : Runs machine (function b) x i t) :
    x.heap.node i = none ∧ t.heap.node i = some (proto functionPrototype) ∧ t.method i = some b := by
  rw [Flow.Linear.runs_iff,function_effect,Option.some.injEq] at ok
  have fresh := allocated x b
  rw [ok] at fresh
  exact fresh

def member (old : Option Descriptor) : Entry → ScriptCode Descriptor
  | .data d => insist old.isNone (.done (.fresh (.primitive d)))
  | .method b => (function b).bind fun i => insist old.isNone (.done (.fresh (.object i)))
  | .accessor setter b =>
    (function b).bind fun i => fetch (accessor setter i old) .done

theorem member_effect (old e x) : effect (member old e) x = descriptor x old e := by
  cases e with
  | data d => cases old <;> rfl
  | method b => cases old <;> rfl
  | accessor setter b =>
    rw [member,sequence,function_effect,descriptor]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases accessor setter (x.allocate b).1 old <;> rfl

def entries (i : ObjectId) : Fields → ScriptCode Unit
  | [] => .done ()
  | (k,e) :: rest => .read fun x => fetch (x.heap.node i) fun o =>
    (member (o.own k) e).bind fun d => .read fun t =>
      .write {t with heap := t.heap.setNode i (o.put k d)} (entries i rest)

theorem entries_effect (i fs x) :
    effect (entries i fs) x = (fill i x fs).map receipt := by
  induction fs generalizing x with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k,e⟩ := kv
    rw [entries,effect,fill]
    apply Flow.Linear.Gate.found
    intro o
    apply Flow.Linear.Gate.value (member_effect (o.own k) e x)
    intro d t
    exact ih _

theorem entries_iff {i fs x t} : Runs machine (entries i fs) x () t ↔ Filled i x fs t := by
  rw [Flow.Linear.runs_iff,entries_effect]
  constructor
  · intro hit
    obtain ⟨_,done,eq⟩ := Assign.map_some hit
    cases eq
    exact filled done
  intro steps
  have complete {x fs t} (all : Filled i x fs t) : fill i x fs = some t := by
    induction all with
    | nil => rfl
    | cons node made _ ih =>
      rw [fill,node,Option.bind_eq_bind,Option.bind_some,made]
      exact ih
  rw [complete steps]
  rfl

end JsProof.Test262.RegExpClosures.ClosureFlow
