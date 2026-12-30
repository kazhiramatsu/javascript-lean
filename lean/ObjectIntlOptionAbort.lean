import ObjectIntlOptionMethods
import ObjectIntlGetString

/-!
The same service allocation precedes each GetOption attempt. The
assertion examines the propagated error's constructor in the resulting
heap. A symbol value raises the intrinsic TypeError directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Coercion
def enter (h : Store) := (h.allocate serviceObject).2
def leave (h : Store) (k : Kind) := final (enter h) k

def abrupt (h : Store) : Kind → Completion Decision
  | .symbol => .typeError
  | _ => .throwValue (.object (enter h).nodes.length)

def run (s : Service) (omitted : Bool) (id : SymbolId) (i : ObjectId)
    (k : Key) (h : Store) : Option (Outcome Unit Decision) :=
  let args := [locale omitted,Value.object i]
  Intl.invoke s 5 (some 5) .undef args h fun newTarget _ _ t => do
    let out ← get reject t newTarget (field "prototype") (.object newTarget) 1
    out.bind fun p u => do
      guard (p = .object 6)
      guard (valid s omitted)
      getString s k (ops id) reject i (enter u)

def Identified (h : Store) : Kind → Prop
  | .symbol => abrupt h .symbol = .typeError ∧ leave h .symbol = enter h
  | k => (enter h).node (enter h).nodes.length = none ∧
    (∀ call, Get call (leave h k) (enter h).nodes.length (field "constructor")
      (.object (enter h).nodes.length) 2 (.normal (.object 1),leave h k))

structure Attempt (s : Service) (omitted : Bool) (id sym : SymbolId) (x : Getter)
    (h : Store) (i : ObjectId) (k : Kind) : Prop where
  reads : ReadTo s reject (enter h) i x.name (Kind.valueAt sym k) (keys s)
  converts : Strings.Coerced (ops id) (enter h) (Kind.valueAt sym k) .string (ops id).codec.asText
    (result (enter h) k,leave h k)
  thrown : run s omitted id i x.name h = some (abrupt h k,leave h k)
  observed : Identified h k

variable {id sym : SymbolId} {h : Store} {s : Service}
  {omitted : Bool} {x : Getter} {i : ObjectId} {o : Object} {k : Kind}

theorem Layout.leave (l : Layout id h) (k : Kind) :
    Layout id (Coercion.leave h k) := by
  cases k with
  | symbol => exact l.alloc _
  | _ => exact (l.alloc _).alloc _

theorem retained {j a} (hit : h.node j = some a) (k : Kind) :
    (leave h k).node j = some a := by
  cases k with
  | symbol => exact Heap.allocate_preserves hit _
  | _ => exact Heap.allocate_preserves (Heap.allocate_preserves hit _) _

theorem identified (l : Layout id h) (k : Kind) : Identified h k := by
  have parent : h.node 2 = some (errorParent 1) := l.parent ⟨.symbol 0,false,false⟩
  have seen : ∀ call, Get call ((enter h).allocate error).2 (enter h).nodes.length
      (field "constructor") (.object (enter h).nodes.length) 2
      (.normal (.object 1),((enter h).allocate error).2) := fun _ =>
    ⟨some ⟨2,.data (.object 1) true false true⟩,.parent (Heap.node_allocate (enter h) error)
      rfl rfl (.own (Heap.allocate_preserves (Heap.allocate_preserves parent _) _) rfl),.data⟩
  cases k with
  | symbol => exact ⟨rfl,rfl⟩
  | _ => exact ⟨Heap.allocate_fresh _ error,seen⟩

theorem attempted (service : valid s omitted = true) (ok : admitted s x = true)
    (l : Layout id h) (bag : h.node i = some o) (d : Data x o (Kind.valueAt sym k)) :
    Attempt s omitted id sym x h i k := by
  have ready : Layout id (enter h) := l.alloc _
  have converted := ready.coerced sym k
  have present : Kind.valueAt sym k ≠ .undef := by cases k <;> intro eq <;> cases eq
  obtain ⟨choices,_,read,text⟩ := selected ok reject (Heap.allocate_preserves bag serviceObject)
    d ready.quiet present converted
  refine ⟨read,converted,?_,identified l k⟩
  have origin : Get reject h 5 (field "prototype") (.object 5) 1 (.normal (.object 6),h) :=
    ⟨some ⟨5,.data (.object 6) false false false⟩,.own l.origin rfl,.data⟩
  unfold run
  rw [Intl.invoked,get_iff.mp origin]
  change (do
    guard (valid s omitted)
    getString s x.name (ops id) reject i (enter h)) = _
  rw [service,enter,text]
  cases k <;> rfl

end JsProof.Objects.Intl.Options.Coercion
