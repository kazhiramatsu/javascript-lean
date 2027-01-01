import FlowFunctionData
import FlowMetadataFile

/-!
A common observation of an arrow with simple parameters. The profile
forgets the prototype chain and code. The module model retains both.
Compare only own properties and show how a successful profile inspection
constrains the actual read and strict assignment in the module.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Functions
open Values Objects Test262 Test262.FunctionMetadata

def arrow (ps : List String) : FunctionValue :=
  ⟨.arrow,none,ps.map fun x => ⟨x,none⟩,true⟩

def slots (ps : List String) (hint : Text) : Object := (arrow ps).slots hint .data

def allocated (r : FunctionMetadata.State) (ps : List String) (hint : Text) : FunctionMetadata.State :=
  ((arrow ps).allocate r hint .data).2

theorem arity (ps : List String) : (arrow ps).arity = ps.length := by
  induction ps with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

theorem properties (ps : List String) (hint : Text) :
    (Flow.Closure.surface ps (some hint)).properties = (slots ps hint).properties := by
  rw [slots,FunctionValue.slots,arity]
  rfl

theorem own (ps : List String) (hint : Text) (k : Key) :
    (Flow.Closure.surface ps (some hint)).own k = (slots ps hint).own k := by
  rw [Object.own,Object.own,properties]

theorem name (ps : List String) (hint : Text) :
    (slots ps hint).own (Flow.key "name") =
      some (.data (Flow.text hint) false false true) := rfl

theorem length (ps : List String) (hint : Text) :
    (slots ps hint).own (Flow.key "length") =
      some (.data (Flow.num ps.length) false false true) := by
  rw [← own]
  rfl

theorem names (ps : List String) (x y : String) :
    (slots ps (Destination.plain x).hint).own (Flow.key "name") =
      some (.data (Flow.text (ascii x)) false false true) ∧
    (slots ps (Destination.grouped x).hint).own (Flow.key "name") =
      some (.data (Flow.text []) false false true) ∧
    (slots ps (Destination.property y x).hint).own (Flow.key "name") =
      some (.data (Flow.text []) false false true) := ⟨rfl,rfl,rfl⟩

variable {m : Flow.Module} {sys : Flow.Machine} {s : Flow.World} {r : FunctionMetadata.State}
  {ps : List String} {hint : Text} {q : Request} {v : JSVal} {t : Store}

theorem creation (m : Flow.Module) (body : List Flow.Stmt)
    (aligned : s.heap.nodes.length = r.h.nodes.length) :
    let i := s.heap.nodes.length
    Creation.eval r hint (.function (arrow ps)) = some (.object i,allocated r ps hint) ∧
    Flow.Runs sys (Flow.eval m (.arrow ps body (some hint))) s (.ok (.object i))
      (Flow.Closure.allocate s ps body (some hint)) ∧
    (allocated r ps hint).h.node i = some (slots ps hint) := by
  refine ⟨?_,Flow.Runs.arrow _ _ _ _,?_⟩
  · rw [aligned]; rfl
  · rw [aligned]; exact Heap.node_allocate _ _

theorem flags {k : Key} {w e c : Bool}
    (has : (slots ps hint).own k = some (.data v w e c)) :
    w = false ∧ e = false ∧ c = true := by
  rw [← own] at has
  change (if k = Flow.key "length" then some (.data (Flow.num ps.length) false false true)
    else if k = Flow.key "name" then some (.data (Flow.text hint) false false true)
    else none : Option Descriptor) = _ at has
  split at has
  · cases has; exact ⟨rfl,rfl,rfl⟩
  · split at has
    · cases has; exact ⟨rfl,rfl,rfl⟩
    · cases has

theorem checked (body : List Flow.Stmt)
    (aligned : s.heap.nodes.length = r.h.nodes.length)
    (fresh : Flow.Module.callableAt m s.heap.nodes.length = none)
    (verified : Inspected (allocated r ps hint).h s.heap.nodes.length q v t) :
    let i := s.heap.nodes.length
    let world := Flow.Closure.allocate s ps body (some hint)
    let k := Key.string q.label
    Flow.Runs sys (Flow.Transfer.inspect m i (·.own k)) world
        (.ok (some (.data v q.writable q.enumerable q.configurable))) world ∧
    Flow.Runs sys (Flow.Act.readAt m i k) world (.ok v) world ∧
    (∀ value, Flow.Runs sys (Flow.Act.writeAt m i k value) world (.error .typeError) world) := by
  obtain ⟨o,node,has⟩ := verified.initial
  have hit : (allocated r ps hint).h.node s.heap.nodes.length = some (slots ps hint) := by
    rw [aligned]; exact Heap.node_allocate _ _
  cases Option.some.inj (hit.symm.trans node)
  have found : Flow.FunctionField m (Flow.Closure.allocate s ps body (some hint)).heap
      s.heap.nodes.length (Flow.Closure.surface ps (some hint)) (.string q.label)
      (.data v q.writable q.enumerable q.configurable)
      (Flow.Closure.save s ps body (some hint)) :=
    ⟨fresh,Flow.Closure.saved _ _ _ _,rfl,Flow.Closure.node _ _ _ _,(own _ _ _).trans has⟩
  refine ⟨found.inspect,?_⟩
  rw [(flags has).1] at found
  exact ⟨found.data,found.readOnly⟩

end JsProof.JSCert.Registered.Functions
