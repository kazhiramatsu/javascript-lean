import Test262ArrayBarrierCall

/-!
Both observed paths expose the saved assignment trace. The ordinary
Script must reach the fixed accessor. A separate strict control stops
inside the earlier trigger getter with a TypeError before callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBarrier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open IteratorCells (plain literal)
open ArrayCallback (Event)
open Properties (Fields)

def field (h : Memory) (i : Nat) (k : Key) (v : V) : Bool :=
  decide (Indexed.read h i k = some v)

def Goal.check (h : Memory) (v : V) : Goal → Bool
  | .truth => GeneratorMeta.truth v
  | .same b => Properties.same v (flag b)
  | .marker => field h global resultKey (flag true)
  | .mapped n i d =>
    match v with
    | .object j => field h j lengthKey (num n) && field h j (indexKey i) (.primitive d)
    | _ => false

def matching (g : Getters) (s : Snapshot) :=
  decide (s.n = g.requested) &&
  (s.after.node source).any fun o =>
    decide (Arrays.lengthOf o = some (g.fixed+1,true) ∧
      o.own (indexKey g.fixed) = some (.accessor (some control) none true false))

def readEvent (g : Getters) (e : Event) :=
  decide (e.index = g.fixed ∧ e.slot = .normal (some (.primitive g.retained)))

def stoppedEvent (g : Getters) (e : Event) :=
  decide (e.index = g.trigger ∧ e.slot = .typeError ∧ e.call = none)

def observed (p : Program) (t : Trail Phase) : Bool :=
  match t.result,t.heap.extra with
  | .normal v,.consumed s =>
    matching p.defs s && (t.events.any (readEvent p.defs) && p.goal.check t.heap v)
  | _,_ => false

def throws (g : Getters) (t : Trail Phase) : Bool :=
  match t.result,t.heap.extra with
  | .typeError,.resized s => matching g s && t.events.any (stoppedEvent g)
  | _,_ => false

def Retained (g : Getters) (s : Snapshot) :=
  s.n = g.requested ∧ ∃ o, s.after.node source = some o ∧
    Arrays.lengthOf o = some (g.fixed+1,true) ∧
    o.own (indexKey g.fixed) = some (.accessor (some control) none true false)

def Seen (p : Program) (t : Trail Phase) :=
  ∃ s v, t.result = .normal v ∧ t.heap.extra = .consumed s ∧ Retained p.defs s ∧
    (∃ e ∈ t.events, e.index = p.defs.fixed ∧
      e.slot = .normal (some (.primitive p.defs.retained))) ∧
    p.goal.check t.heap v = true

def Stopped (g : Getters) (t : Trail Phase) :=
  ∃ s, t.result = .typeError ∧ t.heap.extra = .resized s ∧ Retained g s ∧
    ∃ e ∈ t.events, e.index = g.trigger ∧ e.slot = .typeError ∧ e.call = none

variable {g : Getters} {s : Snapshot} {p : Program} {t : Trail Phase}

theorem retained_snapshot (ok : matching g s = true) : Retained g s := by
  rw [matching,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  have holds := ok.2
  cases node : s.after.node source with
  | none => rw [node] at holds; cases holds
  | some o =>
    rw [node] at holds
    exact ⟨o,rfl,of_decide_eq_true holds⟩

theorem event_witness {events : List Event} {test : Event → Bool}
    (ok : events.any test = true) : ∃ e ∈ events, test e = true := by
  induction events with
  | nil => cases ok
  | cons a es ih =>
    rw [List.any_cons,Bool.or_eq_true] at ok
    rcases ok with yes | later
    · exact ⟨a,.head _,yes⟩
    · obtain ⟨e,mem,found⟩ := ih later
      exact ⟨e,.tail _ mem,found⟩

theorem seen (ok : observed p t = true) : Seen p t := by
  unfold observed at ok
  split at ok
  next v s value phase =>
    rw [Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨e,mem,done⟩ := event_witness ok.2.1
    exact ⟨s,v,value,phase,retained_snapshot ok.1,⟨e,mem,of_decide_eq_true done⟩,ok.2.2⟩
  next => cases ok

theorem stopped (ok : throws g t = true) : Stopped g t := by
  unfold throws at ok
  split at ok
  next s value phase =>
    rw [Bool.and_eq_true] at ok
    obtain ⟨e,mem,done⟩ := event_witness ok.2
    exact ⟨s,value,phase,retained_snapshot ok.1,e,mem,of_decide_eq_true done⟩
  next => cases ok
end JsProof.Test262.ArrayBarrier
