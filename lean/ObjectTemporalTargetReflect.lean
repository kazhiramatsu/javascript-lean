import ObjectTemporalTargetBound
import ObjectReflectConstruct
import ObjectDenseApply

/-!
Reflect.construct passes an explicitly supplied constructible bound
function and a list recovered from a dense array. The prototype getter
accepts only the exact receiver, function identity, and empty argument
list. The fresh exception reaches the caller in the heap that created it.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Target
open Values (Number Text)
open ConstructorRealm (protoKey)
variable {S : Type} {w t u : World S} {v : Payload} {base parentId c p i : ObjectId}
open ArrayCallback.Dense (buffer)
open Reflection
variable {g b fnProto err : ObjectId} {xs : List Value}

def messageKey := Key.string (BoundProperties.ascii "message")

def exception (err : ObjectId) : Object :=
  ({prototype := some err} : Object).put messageKey (.fresh (.primitive (.text [])))

def raising (b g err : ObjectId) : Calls S := fun fn self args heap =>
  if fn = g ∧ self = .object b ∧ args = [] then
    (.throwValue (.object heap.nodes.length),(heap.allocate (exception err)).2)
  else (.typeError,heap)

def abruptOps (b g err : ObjectId) : ConstructorRealm.Ops S := ⟨raising b g err,fun _ => none,1⟩

def canConstruct (base b : ObjectId) : Construct.Enabled S := fun _ k =>
  decide (k = base) || (decide (k = b) && (ClassDefinition.Callable.bound .ordinary).constructor)

theorem enabled (base b : ObjectId) (h : Heap S) :
    Construct.select (canConstruct base b) h (.object base) (some (.object b)) = some (base,b) := by
  have one : canConstruct base b h base = true := by
    rw [canConstruct,decide_eq_true rfl]; rfl
  have two : canConstruct base b h b = true := by
    rw [canConstruct,Bool.or_eq_true]
    right
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true rfl,ClassDefinition.constructor_iff.mpr (.bound .ordinary)⟩
  change (do
    guard (canConstruct base b h base = true)
    guard (canConstruct base b h b = true)
    some (base,b)) = _
  rw [one]
  change (do guard (canConstruct base b h b = true); some (base,b)) = _
  rw [two]
  rfl

def build (w : World S) (base b g err : ObjectId) (xs : List Value) (v : Payload) :
    BoundForward.Build S := fun heap k args target => do
  guard (k = base ∧ args = xs ∧ target = b)
  construct (abruptOps b g err) (fun _ => 0) {w with heap} target v

theorem getter (err : ObjectId)
    (node : w.heap.node b = some ((boundFunction fnProto).put protoKey (traps g))) :
    Get (raising b g err) w.heap b protoKey (.object b) 1
      (.throwValue (.object w.heap.nodes.length),(w.push (exception err) none).heap) := by
  refine ⟨_,.own node (Object.own_put _ _ _),?_⟩
  have h := Read.getter (call := raising b g err) (h := w.heap)
    (this := .object b) (g := g) (s := none) (e := false) (c := false)
  rw [raising,ite_eq_left (And.intro rfl (And.intro rfl rfl))] at h
  exact h

def Reflects (w : World S) (base b g err idx : ObjectId) (xs : List Value) (v : Payload) :=
  Construct.run (canConstruct base b) (ArrayCallback.Dense.base (raising b g err)) xs.length
    (build w base b g err xs v) w.heap (.object base) (.object idx) (some (.object b)) =
    some (.throwValue (.object w.heap.nodes.length),(w.push (exception err) none).heap)

theorem reflects {arrayProto : ObjectId} (base : ObjectId) (v : Payload)
    (array : w.heap.node i = some (buffer (some arrayProto) xs))
    (small : xs.length ≤ Arrays.maxLength)
    (bad : Get (raising b g err) w.heap b protoKey (.object b) 1
      (.throwValue (.object w.heap.nodes.length),(w.push (exception err) none).heap)) :
    Reflects w base b g err i xs v := by
  have collected := FunctionDispatch.DenseApply.collected (raising b g err) array small
  have stop : construct (abruptOps b g err) (fun _ => 0) w b v = _ :=
    propagated (ops := abruptOps b g err) (w := w) bad
  have fired : build w base b g err xs v w.heap base xs b =
      some (.throwValue (.object w.heap.nodes.length),(w.push (exception err) none).heap) := by
    unfold build
    rw [guard,ite_eq_left (And.intro rfl (And.intro rfl rfl))]
    exact stop
  unfold Reflects
  rw [Construct.collected (enabled base b w.heap) collected,fired]
  rfl

end JsProof.Objects.Temporal.Target
