import FlowLocaleInvoke
import FlowLocaleOrdinary
import FlowLinearGuard
import ObjectArrayJoinDense

/-! Collect ordinary array labels through a dense data projection.
The enclosing call still sees the original receiver and may mutate
the heap, even if the projected array is local to the operation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.LocaleInvocation
open Objects (Heap ObjectId Object Key)
open Objects.ArrayJoin.Dense (base)
open Objects.Invocation (Operations)
open Effect (Implements)
open Linear (machine require)
open ObjectEffect (Code)
variable {S : Type}

def fetch (o : Object) (owner i : ObjectId) (k : Key) : Reply S :=
  require (owner = i) <| match o.own k with
    | some (.data x _ _ _) => .done (.normal x)
    | _ => .blocked "no data descriptor"

theorem fetch_iff (o : Object) (owner i : ObjectId) (k : Key) :
    Implements machine (fetch (S:=S) o owner i k)
      (fun h => Objects.ArrayJoin.Dense.fetch o owner h i k) := by
  intro h out t
  rw [Linear.runs_iff,fetch,Linear.require_eq]
  dsimp only [Objects.ArrayJoin.Dense.fetch]
  cases o.own k with
  | none => rfl
  | some d => cases d <;> rfl

def dense (o : Object) (owner : ObjectId) : IndexSearch.Methods S Empty Empty where
  get := fetch o owner
  has _ _ := .blocked "HasProperty not supplied"
  box _ := .blocked "no primitive array receiver"
  convert v := match v with
    | .primitive (.number n) => .done (.normal (Objects.ArraySearch.truncate n))
    | _ => .blocked "expected numeric length"

theorem dense_iff (o : Object) (owner : ObjectId) :
    IndexSearch.Models machine (dense (S:=S) o owner) (base o owner) := by
  refine ⟨fun _ => Implements.blocked _,fetch_iff o owner,fun _ _ => Implements.blocked _,?_⟩
  intro v
  cases v with
  | primitive d =>
    cases d with
    | number => exact Implements.done _
    | _ => exact Implements.blocked _
  | _ => exact Implements.blocked _

def label (v : Objects.Value) : Code S Empty Empty Values.Text :=
  match v with
  | .primitive (.text s) => .done (.normal s)
  | _ => .blocked "expected string label"

def localArray (o : Object) (owner : ObjectId) (ops : Operations S) (m : Methods S) (k : Key) :
    LocaleSchedule.Methods S Empty Empty :=
  ⟨dense o owner,fun v args => invoke ops m v k args,label⟩

def denseOps (o : Object) (owner : ObjectId) (ops : Operations S) (k : Key) :
    Objects.TypedArrays.Locale.Ops S where
  base := base o owner
  invoke h v args := Objects.Invocation.invoke ops h v k args
  text h v := do
    let .primitive (.text s) := v | none
    return (.normal s,h)

theorem local_iff {m : Methods S} {ops : Operations S}
    (ok : Models m ops) (o : Object) (owner : ObjectId) (k : Key) :
    LocaleSchedule.Models machine (localArray o owner ops m k) (denseOps o owner ops k) := by
  refine ⟨dense_iff o owner,fun v args => invoke_iff ok v k args,?_⟩
  intro v
  cases v with
  | primitive d =>
    cases d with
    | text => exact Implements.done _
    | _ => exact Implements.blocked _
  | _ => exact Implements.blocked _

end JsProof.Flow.LocaleInvocation
