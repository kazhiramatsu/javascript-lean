import FlowClassOrdinarySet
import FlowClassLinearFallback
import FlowClassInspect
import FlowClassSeries

/-! A data-only subset of ordinary property access. An accessor read
    blocks. A write must reach a successful Set without user code. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.DataPath
open Objects (Heap ObjectId Key)
open Linear (Code machine effect sequence effect_of_implements)
open Linear.Query (Reads)

variable {S : Type}

def read (i : ObjectId) (k : Key) : Code (Heap S) Objects.Value :=
  .read fun h =>
  (OrdinaryAccess.lookup i k h.nodes.length).bind fun
    | none => .done .undef
    | some ⟨_,.data v ..⟩ => .done v
    | _ => .blocked "accessor in data-only read"

def load (h : Heap S) (i : ObjectId) (k : Key) : Option Objects.Value := do
  match ← Objects.search h i k h.nodes.length with
  | none => return .undef
  | some ⟨_,.data v ..⟩ => return v
  | _ => none

theorem read_effect (i k) (h : Heap S) : Reads h (read i k) (load h i k) := by
  rw [Reads,read,effect,sequence,effect_of_implements (OrdinaryAccess.lookup_iff ..),load]
  cases Objects.search h i k h.nodes.length with
  | none => rfl
  | some hit =>
    cases hit with
    | none => rfl
    | some found => rcases found with ⟨owner,d⟩; cases d <;> rfl

def reject : OrdinaryAccess.Dispatcher S Empty Empty := fun _ _ _ => .done .typeError
def denied : Objects.Calls S := fun _ _ _ h => (.typeError,h)

theorem rejects : OrdinaryAccess.Dispatches (machine (W := Heap S)) reject denied :=
  fun _ _ _ => Effect.Implements.done _

def write (i : ObjectId) (k : Key) (v : Objects.Value) : Code (Heap S) Unit :=
  .read fun h =>
  (OrdinaryAccess.set reject i k v (.object i) h.nodes.length).bind fun
    | .normal true => .done ()
    | _ => .blocked "ordinary write rejected"

def store (h : Heap S) (i : ObjectId) (k : Key) (v : Objects.Value) : Option (Heap S) := do
  let (.normal true,t) ← Objects.set denied h i k v (.object i) h.nodes.length | none
  return t

theorem write_effect (i k v) (h : Heap S) :
    effect (write i k v) h = (store h i k v).map Linear.Commands.receipt := by
  rw [write,effect,sequence,effect_of_implements (OrdinaryAccess.set_iff rejects ..),store]
  cases Objects.set denied h i k v (.object i) h.nodes.length with
  | none => rfl
  | some pair => rcases pair with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

end JsProof.Flow.DataPath
