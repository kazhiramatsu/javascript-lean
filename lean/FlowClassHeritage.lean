import FlowClassOrdinaryGet
import ObjectClassHeritage

/-! Class heritage in a VM with arbitrary effectful prototype reads.
    The constructor test precedes the first read. A failed test keeps the
    initial state even if the read itself would throw or block. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ClassHeritage
open Objects (Heap ObjectId)
open Objects.ClassDefinition (Heritage Parent checked select Selected select_iff)
open ObjectEffect (Code next)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R} {ops : Heritage S}

abbrev Reader (S Q R : Type) := ObjectId → Code S Q R Objects.Value

def Reads (sys : System (Heap S) Q R) (ops : Heritage S) (read : Reader S Q R) :=
  ∀ id, ops.constructor id = true → Implements sys (read id) (fun h => ops.read h id)

def choose (ops : Heritage S) (read : Reader S Q R) : Objects.Value → Code S Q R Parent
  | .primitive .null => .done (.normal ⟨ops.functionPrototype,none⟩)
  | .object id => .read fun _ =>
    if ops.constructor id then next (read id) fun v => .done (checked id v)
    else .done .typeError
  | _ => .done .typeError

variable {read : Reader S Q R} {v : Objects.Value} {h t : Heap S} {out : Objects.Completion Parent}

theorem skipped {id} (no : ops.constructor id = false) :
    Runs sys (choose ops read (.object id)) h out t ↔ (.typeError,h) = (out,t) := by
  rw [choose,Runs.read_iff,no]
  exact (Implements.done _).trans (Option.some.injEq _ _).to_iff

theorem choose_iff (ok : Reads sys ops read) (value) :
    Implements sys (choose ops read value) (fun h => select ops h value) := by
  cases value with
  | object id =>
    intro s out t
    dsimp only [select,Objects.ClassDefinition.objectParent]
    rw [choose,Runs.read_iff]
    cases cond : ops.constructor id with
    | false => exact Implements.done _
    | true =>
      exact ObjectEffect.chain (ok id cond)
        (g := fun v h => some (checked id v,h)) (fun _ => Implements.done _)
  | primitive d => cases d <;> exact Implements.done _
  | symbol _ => exact Implements.done _

theorem selected (ok : Reads sys ops read) :
    Runs sys (choose ops read v) h out t ↔ Selected ops h v (out,t) :=
  (choose_iff ok v).trans select_iff

theorem ordinary {call : Objects.Calls S} {fire : OrdinaryAccess.Dispatcher S Q R}
    {key : Objects.Key} (ok : OrdinaryAccess.Dispatches sys fire call)
    (same : ∀ h id, ops.read h id = Objects.get call h id key (.object id) h.nodes.length) :
    Reads sys ops (fun id => .read fun h =>
      OrdinaryAccess.get fire id key (.object id) h.nodes.length) := by
  intro id _ s outcome last
  dsimp only
  rw [Runs.read_iff,same]
  exact OrdinaryAccess.get_iff ok ..

end JsProof.Flow.ClassHeritage
