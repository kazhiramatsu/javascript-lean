import FlowOrdinaryFacts
import FlowLiteral
import FlowCallable

/-!
Each method definition records the original object as its home. A call
through a different object still supplies that object's receiver. Getter
and setter definitions merge only while an accessor remains in the slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor)

namespace Method

def placed (o : Object) (k : Key) (kind : MethodKind) (fn : Nat) : Object :=
  o.put k (Act.methodField kind fn (o.own k))

def install (s : World) (id : Nat) (o : Object) (k : Key) (kind : MethodKind)
    (ps : List String) (body : List Stmt) : World :=
  let t := Closure.method s id k kind ps body
  {t with heap := t.heap.setNode id (placed o k kind s.heap.nodes.length)}

variable {m : Module} {sys : Machine} {s t : World} {id : Nat} {o : Object}
  {k : Key} {kind : MethodKind} {ps : List String} {body : List Stmt}

theorem executed (node : s.heap.node id = some o) (k kind ps body) :
    let fn := s.heap.nodes.length
    let after := Closure.method s id k kind ps body
    Runs sys (Act.defineMethod id k kind (.object fn)) after (.ok ())
      (install s id o k kind ps body) := by
  have keep : (Closure.method s id k kind ps body).heap.node id = some o :=
    Objects.Heap.allocate_preserves node _
  dsimp only
  rw [Act.defineMethod,Runs.read_iff,keep]
  exact .write .done

theorem field (node : s.heap.node id = some o) (k kind ps body)
    {fs : List (Option Expr × Expr)}
    (tail : Runs sys (members m id fs) (install s id o k kind ps body) (.ok ()) t) :
    Runs sys (members m id ((some (.lit (keyValue k)),.method kind ps body)::fs))
      s (.ok ()) t := by
  have raw : Runs sys (eval m (.lit (keyValue k))) s (.ok (keyValue k)) s := .done
  have create : Runs sys (Closure.createMethod id k kind ps body) s
      (.ok (.object s.heap.nodes.length)) (Closure.method s id k kind ps body) :=
    .read (.write .done)
  rw [members]
  apply raw.thenDo
  rw [Act.toKey,staticKey]
  exact create.thenDo ((executed node k kind ps body).thenDo tail)

theorem home (node : s.heap.node id = some o) (k kind ps body) :
    (install s id o k kind ps body).heap.node id = some (placed o k kind s.heap.nodes.length) :=
  Objects.Heap.node_setNode (Objects.Heap.allocate_preserves node _) _

theorem executable (s : World) (id o k kind ps body) :
    closureAt (install s id o k kind ps body).heap s.heap.nodes.length =
      some (Closure.bind s none ps body (Closure.displayName kind k) (.method id)) :=
  Closure.method_saved _ _ _ _ _ _

theorem shape (node : s.heap.node id = some o) (k kind ps body) :
    (install s id o k kind ps body).heap.node s.heap.nodes.length =
      some (Closure.surface ps (Closure.displayName kind k)) := by
  have ne : s.heap.nodes.length ≠ id := (Nat.ne_of_lt (Objects.Heap.node_lt node)).symm
  dsimp only [install]
  rw [Objects.Heap.node_setNode_other _ ne]
  exact Closure.method_node _ _ _ _ _ _

theorem other (id o k kind ps body)
    {j : Nat} {obj : Object} (different : j ≠ id) (hit : s.heap.node j = some obj) :
    (install s id o k kind ps body).heap.node j = some obj := by
  dsimp only [install]
  rw [Objects.Heap.node_setNode_other _ different]
  exact Objects.Heap.allocate_preserves hit _

theorem paired (o : Object) (k : Key) (g p : Nat) :
    (placed (placed o k .getter g) k .setter p).own k =
        some (.accessor (some g) (some p) true true) ∧
      (placed (placed o k .setter p) k .getter g).own k =
        some (.accessor (some g) (some p) true true) := by
  unfold placed
  constructor <;> rw [Object.own_put,Object.own_put] <;> rfl

theorem interrupted (o : Object) (k : Key) (v : Val) (g p : Nat) :
    (placed ((placed o k .getter g).put k (.fresh v)) k .setter p).own k =
      some (.accessor none (some p) true true) := by
  unfold placed
  rw [Object.own_put,Object.own_put]
  rfl

end Method

theorem Runs.thisResolved {s : World} {sys : Machine} {v : Val} (m : Module)
    (ready : Env.current s = some (.ok v)) :
    Runs sys (eval m .self) s (.ok v) s := by
  apply Runs.value
  rw [evaluate]
  apply Runs.rvalue
  rw [Act.thisValue,Runs.read_iff,ready]
  exact .done

theorem Runs.thisValue {s : World} {sys : Machine} (m : Module)
    (direct : Env.thisSlot s.frames = none) :
    Runs sys (eval m .self) s (.ok s.receiver) s :=
  Runs.thisResolved m (by rw [Env.current,direct])

def Closure.scripted (fn : Closure) : Bool :=
  match fn.mode with
  | .lexical | .method _ | .ordinary => true
  | _ => false

theorem Runs.returnThis {s : World} {m : Module} {fn : Closure} {i : Nat}
    {cs : Contracts} (receiver : Val) (args : List Val)
    (fresh : Module.callableAt m i = none) (saved : closureAt s.heap i = some fn)
    (body : fn.body = [.ret .self]) (scripted : fn.scripted = true)
    (direct : Env.thisSlot (Env.params fn.params args :: fn.frames) = none) :
    Runs (guarded m cs) (.send (.invoke i receiver args)) s
      (.ok (fn.effective receiver)) s := by
  apply (Runs.guarded_closure fresh saved).mpr
  refine ⟨fn.start args s.heap receiver,?_,rfl⟩
  have run : Runs (guarded m cs) (Act.finishCall (execList m fn.body))
      (fn.start args s.heap receiver) (.ok (fn.effective receiver)) (fn.start args s.heap receiver) := by
    rw [body]
    exact Runs.returned (Runs.thisValue m direct)
  unfold Closure.callCode Closure.classData
  unfold Closure.scripted at scripted
  cases kind : fn.mode <;> rw [kind] at scripted <;> first | exact run | contradiction

end JsProof.Flow
