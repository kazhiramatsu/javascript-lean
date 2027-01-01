import FlowClassCopySetup
import Test262CopyAssertions

/-! Each relation is checked on the live heap. An ordinary read can
    execute a getter. In particular a symbol label lookup takes place
    only after that read has finished. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CopyScripts.CopyFlow
open Values (Text Number)
open Objects (Key ObjectId Descriptor Object)
open Flow (Runs)
open Flow.Linear (effect machine expansion sequence runs_iff effect_of_implements)

variable {h t : Realm} {i : ObjectId}

def readAt (id : ObjectId) (k : Key) : Command V :=
  .read fun s =>
    (Flow.OrdinaryAccess.get fire id k (.object id) s.nodes.length).bind fun
      | .normal value => .done value
      | _ => .blocked "property read failed"

theorem read_effect (id k s) :
    effect (readAt id k) s = CopyScripts.read s id k := by
  rw [readAt,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.get_iff calls_iff ..)]
  unfold CopyScripts.read
  cases Objects.get callbacks s id k (.object id) s.nodes.length with
  | none => rfl
  | some out => rcases out with ⟨_|_|_,_⟩ <;> rfl

theorem read_iff {k v} : Runs machine (readAt i k) h v t ↔
    Objects.Get callbacks h i k (.object i) h.nodes.length (.normal v,t) := by
  rw [runs_iff,read_effect,CopyScripts.read_iff]

def symbolName : V → Command V
  | .symbol id => .read fun s =>
    Flow.Linear.fetch (Realm.label s id) fun desc =>
      .done (.primitive (.text (Assignments.ascii "Symbol(" ++ desc ++ [41])))
  | _ => .blocked "not a symbol"

def observe : Observation → Command V
  | .property id name => .read fun s =>
    Flow.Linear.fetch (s.lookup id) fun i => (key name).bind (readAt i)
  | .symbolText name => .read fun s =>
    Flow.Linear.fetch (s.lookup "obj") fun i =>
      (readAt i (.string name)).bind symbolName
  | .keyCount id => .read fun s =>
    Flow.Linear.fetch (s.lookup id) fun i =>
      Flow.Linear.fetch (s.node i) fun o => .done (num (keys o).length)
  | .owns id name => .read fun s =>
    Flow.Linear.fetch (s.lookup id) fun i =>
      (key name).bind fun k => .read fun t =>
        Flow.Linear.fetch (t.node i) fun o => .done (.primitive (.flag (o.own k).isSome))
  | .flag => .read fun s =>
    Flow.Linear.fetch s.extra.flag fun v => .done (.primitive (.flag v))
  | .count => .read fun s =>
    Flow.Linear.fetch s.extra.count fun n => .done (num n)

theorem observation_effect (s : Realm) (x : Observation) :
    effect (observe x) s = x.eval s := by
  cases x with
  | flag => rw [observe,effect,Flow.Linear.lookup,Observation.eval]; cases s.extra.flag <;> rfl
  | count => rw [observe,effect,Flow.Linear.lookup,Observation.eval]; cases s.extra.count <;> rfl
  | keyCount id =>
    rw [observe,effect,Flow.Linear.lookup,Observation.eval]
    cases s.lookup id with
    | none => rfl
    | some i =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [Flow.Linear.lookup]
      cases s.node i <;> rfl
  | property id name =>
    rw [observe,effect,Flow.Linear.lookup,Observation.eval]
    cases s.lookup id with
    | none => rfl
    | some i =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,key,Flow.Linear.action]
      cases name.eval s with
      | none => rfl
      | some pair => cases pair; exact read_effect ..
  | owns id name =>
    rw [observe,effect,Flow.Linear.lookup,Observation.eval]
    cases s.lookup id with
    | none => rfl
    | some i =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,key,Flow.Linear.action]
      cases name.eval s with
      | none => rfl
      | some pair =>
        rcases pair with ⟨k,u⟩
        simp only [Option.bind_eq_bind,Option.bind_some,effect]
        rw [Flow.Linear.lookup]
        cases u.node i <;> rfl
  | symbolText name =>
    rw [observe,effect,Flow.Linear.lookup,Observation.eval]
    cases s.lookup "obj" with
    | none => rfl
    | some i =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,read_effect]
      cases CopyScripts.read s i (.string name) with
      | none => rfl
      | some pair =>
        rcases pair with ⟨_|_|id,u⟩ <;> try rfl
        change effect (symbolName (.symbol id)) u = _
        rw [symbolName,effect,Flow.Linear.lookup]
        simp only [Option.bind_some]
        cases Realm.label u id <;> rfl

end JsProof.Test262.CopyScripts.CopyFlow
