import JModelIteratorReturn
import FlowClassOrdinarySet

/-!
Ordinary property operations walk the prototype chain, dispatch accessors on the original receiver and retain post-callback heaps for both successful and abrupt completions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorProperty
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment
open Assignment.Closing (Hooks returnKey)
open Flow.Linear (Code effect sequence continue_eq)
open KeyedConstruction (read read_eq dispatch)
variable {S A : Type} {ops : Hooks S} {i : ObjectId} {h t : Heap S}

def hooks (call : Calls S) : Hooks S := ⟨call,fun _ _ => false⟩

def load (call : Calls S) (i : ObjectId) (k : Key) :=
  read (hooks call) i k

def assign (call : Calls S) (i : ObjectId) (k : Key) (v : Objects.Value) :
    Code (Heap S) (Objects.Completion Bool) :=
  .read fun h => Flow.OrdinaryAccess.set (dispatch (hooks call)) i k v (.object i) h.nodes.length

theorem load_eq (call : Calls S) (i : ObjectId) (k : Key) (h : Heap S) :
    effect (load call i k) h = Objects.get call h i k (.object i) h.nodes.length :=
  read_eq _ _ _ _

theorem assign_eq (call : Calls S) (i : ObjectId) (k : Key) (v : Objects.Value) (h : Heap S) :
    effect (assign call i k v) h = Objects.set call h i k v (.object i) h.nodes.length :=
  Flow.Linear.implementation_eq (Flow.OrdinaryAccess.set_iff
    (KeyedConstruction.dispatches (hooks call)) _ _ _ _ h.nodes.length) h

theorem loaded {call : Calls S} {k : Key} {r : Objects.Completion Objects.Value} :
    Ends (load call i k) h r t ↔ Get call h i k (.object i) h.nodes.length (r,t) := by
  rw [relation,Flow.Linear.runs_iff,load_eq,get_iff]

theorem assigned {call : Calls S} {k : Key} {v : Objects.Value} {r : Objects.Completion Bool} :
    Ends (assign call i k v) h r t ↔ Set call h i k v (.object i) h.nodes.length (r,t) := by
  rw [relation,Flow.Linear.runs_iff,assign_eq,set_iff]

end JsProof.JSCert.Registered.IteratorProperty
