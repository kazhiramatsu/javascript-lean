import FlowClassDataPath
import FlowClassLineage
import FlowClassLinearScope
import FlowClassFramed
import Test262ObjectLineage

/-! Installing a local constructor allocates its function and prototype
    separately. The constructor back-pointer must refer to the former. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

abbrev Code := Flow.Linear.Code World
abbrev Answer := Objects.Completion V

def load (i : ObjectId) (k : Key) : Code V :=
  insist (i != globalId) (Flow.DataPath.read i k)

theorem loaded (i k h) : Reads h (load i k) (read h i k) :=
  (Flow.DataPath.read_effect i k h).insist

def store (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  Flow.DataPath.write i k v

theorem stored (i k v h) : effect (store i k v) h = (write h i k v).map receipt := by
  rw [store,Flow.DataPath.write_effect,Flow.DataPath.store,write]
  unfold Flow.DataPath.denied
  cases Objects.set (fun _ _ _ s => (.typeError,s)) h i k v (.object i) h.nodes.length with
  | none => rfl
  | some pair => rcases pair with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

def make (o : Object) : Code ObjectId := emit fun h => h.allocate o

def object (o : Object) : Code V := (make o).bind fun i => .done (.object i)

theorem object_effect (o h) : effect (object o) h = some (allocate h o) := by rfl

def install (arity : Nat) (derived : Bool) (push : State → ObjectId → State) : Code V :=
  .read fun h =>
  let parent := if derived then some Brand.ordinary.ctor else functionParent
  let base := {(ObjectBox.functionObject arity) with prototype := parent}
  let fn := base.put (key "prototype") (.data (.object (h.nodes.length+1)) (!derived) false false)
  (make fn).bind fun i =>
  let proto : Object := {prototype := objectParent, properties := [(key "constructor",.data (.object i) true false true)]}
  (make proto).bind fun _ =>
  .read fun t => .write {t with extra := push t.extra i} (.done (.object i))

def generate (kind : FunctionKind) : Code V :=
  let arity := match kind with
    | .ordinary params _ => params.length
    | .sum .. => 2
    | _ => 0
  let derived := match kind with | .subclass => true | _ => false
  install arity derived fun s i => {s with functions := (i,kind)::s.functions}

theorem generated_effect (kind h) : effect (generate kind) h = some (generated h kind) := by rfl

def closure (m : Method) : Code V :=
  install 0 false fun s i => {s with methods := (i,m)::s.methods}

theorem closure_effect (m h) : effect (closure m) h = some (methodObject h m) := by rfl

def data (o : Object) : List (Key × V) → Code Object
  | [] => .done o
  | (k,v) :: rest => .read fun _ => data (o.put k (.fresh v)) rest

theorem data_effect (o fields h) :
    effect (data o fields) h =
      some (fields.foldl (fun t p => t.put p.1 (.fresh p.2)) o,h) := by
  induction fields generalizing o with
  | nil => rfl
  | cons p fields ih => cases p; exact ih _

end JsProof.Test262.ObjectLineage.LineageFlow
