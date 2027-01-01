import FlowClassYieldSpreadSelect
import FlowClassYieldSpreadCommand
import FlowClassEvents

/-! Build the initial objects, observe private-name absence if requested,
    and retrieve the actual generator callable before the first next. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)

def initialSlots (s : Setup) : Code Data (List (String × V)) :=
  let slots := s.reserved.toList.map fun x => (x,Objects.Value.undef)
  match s.array with
  | none => .done slots
  | some (name,xs) => (array xs).bind fun i => .done ((name,.object i) :: slots)

theorem initialSlots_effect (s) :
    effect (initialSlots s) {} = s.initial.map fun pair => (pair.2,pair.1) := by
  unfold initialSlots Setup.initial
  cases s.array with
  | none => rfl
  | some entry =>
    rcases entry with ⟨name,xs⟩
    dsimp only
    rw [sequence,array_effect]
    cases Data.array {} xs <;> rfl

def prepare (p : Program) : Code Data State :=
  insist p.valid <|
  (initialSlots p.setup).bind fun slots =>
  (store.embed (install p.definition.home)).bind fun binding =>
  .read fun d => .done {
    data := d
    slots
    blocked := p.iterator :: p.setup.counter :: p.definition.home.names
    binding
    body := p.definition.body
    count := p.setup.start }

theorem prepare_effect (p) :
    effect (prepare p) {} = p.prepare.map fun s => (s,s.data) := by
  rw [prepare,Program.prepare]
  cases p.valid
  · rfl
  simp only [insist,guard,ite_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  rw [sequence,initialSlots_effect]
  cases p.setup.initial with
  | none => rfl
  | some init =>
    rcases init with ⟨d,slots⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [sequence,Cell.embedded,install_effect]
    dsimp only [store]
    cases Home.install d.heap p.definition.home <;> rfl

def heap : Cell State Store where
  get s := s.data.heap
  put s h := {s with data := {s.data with heap := h}}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def launch : Code State Unit :=
  .read fun s => heap.embed (select s.binding)

theorem launch_effect (s) :
    effect launch s = s.launch.map fun t => ((),t) := by
  rw [launch,effect,Cell.embedded,select_effect,State.launch]
  dsimp only [heap]
  cases s.binding.select s.data.heap <;> rfl

def observe := Flow.Events.compile probe

theorem observe_effect (ps s) :
    effect (observe ps) s = (pre s ps).map fun events => (events,s) := by
  unfold observe
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [Flow.Events.compile,sequence,probe_effect,pre]
    cases Probe.check s p with
    | none => rfl
    | some e =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [sequence,ih]
      cases pre s ps <;> rfl

end JsProof.Test262.YieldSpread.YieldFlow
