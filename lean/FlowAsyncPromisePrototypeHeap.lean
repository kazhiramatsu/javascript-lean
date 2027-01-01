import FlowClassOrdinarySet
import FlowClassLinearFallback
import FlowLinearStore
import Test262AsyncPromisePrototypeThen

/-!
Prototype access uses the ordinary search, descriptor, receiver and
callback plans. Array construction uses own data properties. The
control assignment to an inherited setter throws on the very same
element that can be installed as an own property by array creation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromisePrototypeComposition
open AsyncPromisePrototype
open PromiseMethod (World Job)
open AsyncPromiseOrder (State Group)
open Flow.Linear (Code effect store machine expansion fetch insist)


def fire : Flow.OrdinaryAccess.Dispatcher (List Invocation) Empty Empty :=
  fun id receiver args => .read fun h =>
    .write {h with extra := h.extra ++ [⟨id,receiver,args⟩]} <|
      .done (if id == getter then .throwValue (.object sentinel)
        else if id == setter then .throwValue (.object 8) else .typeError)

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire calls := by
  intro id receiver args h v t
  rw [Flow.Linear.runs_iff]
  dsimp only [fire,calls]
  cases (id == getter) <;> cases (id == setter) <;> rfl

def read (id : Objects.ObjectId) (k : Objects.Key) :=
  Flow.OrdinaryAccess.get fire id k (.object id) 2

theorem read_eq (id : Objects.ObjectId) (k : Objects.Key) (h : Heap) :
    effect (read id k) h = get h id k :=
  Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.get_iff dispatches id k (.object id) 2) h

def write (id : Objects.ObjectId) (k : Objects.Key) (v : Objects.Value) (fuel : Nat) :=
  Flow.OrdinaryAccess.set fire id k v (.object id) fuel

theorem write_eq (id : Objects.ObjectId) (k : Objects.Key) (v : Objects.Value)
    (fuel : Nat) (h : Heap) :
    effect (write id k v fuel) h = Objects.set calls h id k v (.object id) fuel :=
  Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.set_iff dispatches id k v (.object id) fuel) h

def array (id : Objects.ObjectId) (vs : List Objects.Value) : Code Heap Unit :=
  .read fun h => fetch (h.node id) fun _ =>
    fetch (Objects.Arrays.literal (some proto) (vs.map some)) fun a =>
      .write (h.setNode id a) (.done ())

theorem array_eq (id : Objects.ObjectId) (vs : List Objects.Value) (h : Heap) :
    store (array id vs) h = allocate h id vs := by
  rw [array,Flow.Linear.store_read,Flow.Linear.store_fetch,allocate]
  cases h.node id with
  | none => rfl
  | some _ =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.store_fetch]; rfl

theorem data_or_setter (v : Objects.Value) :
    let h := protectedHeap.setNode source vacant
    let own := protectedHeap.setNode source (occupied v)
    Flow.VM.Trace expansion (Flow.VM.start (array source [v]) protectedHeap)
        (Flow.VM.start (.done ()) own) ∧
      Flow.VM.Trace expansion (Flow.VM.start (read source zero) own)
        (Flow.VM.start (.done (.normal v)) own) ∧
      Flow.VM.Trace expansion (Flow.VM.start (write source zero v 2) h)
        (Flow.VM.start (.done (.throwValue (.object 8)))
          {h with extra := [⟨setter,.object source,[v]⟩]}) := by
  intro h own
  rw [Flow.Linear.store_trace,array_eq,Flow.Linear.trace_iff,read_eq,
    Flow.Linear.trace_iff,write_eq]
  exact ⟨(create_own v).1,(create_own v).2,assign_calls v⟩

end JsProof.Test262.AsyncPromisePrototypeComposition
