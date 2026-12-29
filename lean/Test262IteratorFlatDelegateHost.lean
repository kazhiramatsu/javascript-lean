import Test262IteratorMapped
import Test262YieldDelegateRules

/-! A generator delegates to a freshly constructed dense array.
Unlike IteratorNext on the outer source, the synchronous yield*
protocol forwards one explicit undefined to the captured next. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorFlatDelegate
open Objects
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell root valuesFn)
open IteratorStream (listProto arrayNext)
open IteratorMapped (store advance load)
open YieldDelegate (Field)

def property : Field → Key
  | .iterator => IteratorStream.iteratorKey
  | .next => key "next"
  | .leave => key "return"
  | .raise => key "throw"
  | .done => key "done"
  | .value => key "value"

def openDelegate (h : Memory) (array : ObjectId) : ObjectId × Memory :=
  let (i,t) := h.allocate {prototype := some listProto}
  (i,store i (Iteration.Indexed.start t array .value))

theorem opened (h : Memory) (array : ObjectId) :
    let (i,t) := openDelegate h array
    h.node i = none ∧ load i t = some ⟨some array,.value,0⟩ :=
  ⟨h.allocate_fresh {prototype := some listProto},IteratorMapped.restored _ _⟩

def send (h : Memory) (i : ObjectId) :
    V → List V → Option (YieldDelegate.Response × Memory)
  | .object fn,[.primitive .undef] => do
    guard (decide (fn = arrayNext))
    let (.normal v,t) ← advance i h | none
    return (.ok v,t)
  | _,_ => none

def host : YieldDelegate.Host Memory := fun h query => do
  match query with
  | .get i k =>
    let v ← IteratorPlan.staticRead h i (property k)
    return (.ok v,h)
  | .call .iterator i (.object fn) [] =>
    guard (decide (fn = valuesFn))
    let (iter,t) := openDelegate h i
    return (.ok (.object iter),t)
  | .call (.method .next) i fn args => send h i fn args
  | _ => none

theorem read {h i k v t} (ok : host h (.get i k) = some (.ok v,t)) (call : Calls Cell) :
    t = h ∧ Get call h i (property k) (.object i) h.nodes.length (.normal v,t) := by
  unfold host at ok
  obtain ⟨_,hit,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨rfl,IteratorPlan.static_get hit call⟩

theorem forwarded {h i fn args result t}
    (ok : host h (.call (.method .next) i fn args) = some (.ok result,t)) :
    fn = .object arrayNext ∧ args = [.undef] ∧
      ∃ c j w, load i h = some c ∧
        Iteration.Indexed.Step (Iteration.Indexed.plain IteratorPass.layout) ⟨h,c⟩ (j,w) ∧
        result = .object j ∧ t = store i w := by
  change send h i fn args = some (.ok result,t) at ok
  unfold send at ok
  split at ok
  next =>
    obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next eq =>
      cases eq
      cases rest
      obtain ⟨c,j,w,found,step,ans,_⟩ := IteratorMapped.advanced ran
      cases ans
      exact ⟨congrArg Objects.Value.object (of_decide_eq_true (guarded test)),rfl,c,j,w,found,step,rfl,rfl⟩
    · cases rest
  · cases ok

end JsProof.Test262.IteratorFlatDelegate
