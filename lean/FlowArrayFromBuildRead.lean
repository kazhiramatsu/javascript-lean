import FlowArrayFromBuildConstruct
import FlowClassLineage
import FlowLinearQuery

/-! Read the constructor's actual prototype before walking the target's
parents. Data-only reads and the walk cannot mutate the outer realm. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuildComposition
open Flow.Linear (Code effect machine fetch insist require sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorBuild
open GeneratorMeta (V key)
variable {p : IteratorBuild.Program} {h t : Memory} {i : ObjectId} {v : V}

open Flow.Linear.Query (Op eval)
open Flow.Linear (isolate)

def data (h : Memory) (i : ObjectId) (k : Key) : Code Unit V :=
  (isolate h (Flow.IndexedRead.read i k)).bind fun answer => .done answer.1

theorem data_eq (h : Memory) (i : ObjectId) (k : Key) :
    eval (data h i k) = Indexed.read h i k := by
  rw [data,Flow.Linear.Query.bind,Flow.Linear.Query.run,Flow.IndexedRead.read_effect]
  cases Indexed.read h i k <;> rfl

def read (h : Memory) (i : ObjectId) (k : Key) (v : V) : Code Unit Unit :=
  (data h i k).bind fun actual => insist (decide (actual = v)) (.done ())

theorem read_eq (h : Memory) (i : ObjectId) (k : Key) (v : V) :
    eval (read h i k v) = IteratorBuild.read h i k v := by
  rw [read,Flow.Linear.Query.bind,data_eq,IteratorBuild.read]
  cases Indexed.read h i k with
  | none => rfl
  | some x =>
    dsimp only [Bind.bind,Option.bind]
    by_cases same : x = v
    · cases same; rw [decide_eq_true rfl,decide_eq_true rfl]; rfl
    · rw [decide_eq_false same,decide_eq_false (fun eq => same (Option.some.inj eq))]; rfl

def instanceOf (h : Memory) (i ctor : ObjectId) : Code Unit Unit :=
  (data h ctor (key "prototype")).bind fun
  | .object proto =>
    (isolate h (Flow.PrototypeGraph.contains i proto)).bind fun result =>
      insist result.1 (.done ())
  | _ => .blocked "prototype is not an object"

theorem instance_eq (h : Memory) (i ctor : ObjectId) :
    eval (instanceOf h i ctor) = IteratorBuild.instanceOf h i ctor := by
  rw [instanceOf,Flow.Linear.Query.bind,data_eq,IteratorBuild.instanceOf]
  apply Flow.Linear.continue_eq
  intro proto
  cases proto with
  | object addr =>
    rw [Flow.Linear.Query.bind,Flow.Linear.Query.run,Flow.PrototypeGraph.contains_effect]
    dsimp only
    cases Objects.Lineage.contains h i addr with
    | none => rfl
    | some b => cases b <;> rfl
  | _ => rfl

theorem reaches {ctor : ObjectId} (ran : Runs machine (instanceOf h i ctor) () () ()) :
    ∃ proto, (∀ call, Objects.Get call h ctor (key "prototype") (.object ctor) h.nodes.length
      (.normal (.object proto),h)) ∧ Objects.Reach h i proto := by
  rw [← Flow.VM.execution_iff,Flow.Linear.Query.trace,instance_eq] at ran
  exact checked_instance ran

end JsProof.Test262.IteratorBuildComposition
