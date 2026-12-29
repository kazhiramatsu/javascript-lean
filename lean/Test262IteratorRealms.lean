import Test262IteratorAdapt
import ObjectBoundForward

/-! Two disjoint sets of iterator intrinsics. Object references
and accessor ids are relocated together. Property keys, including
the shared well-known @@iterator symbol, stay unchanged. The host
operation supplies the fresh guest global exactly once. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorRealms
open Objects Values
open GeneratorMeta (V key)
open IteratorTrace (Cell Memory root arrayProto valuesFn)
open IteratorPlan (Method hidden iterCtor iterProto ctorObject staticRead static_get)

inductive Side where
  | main | guest
  deriving Repr, Lean.ToExpr, DecidableEq

def typeErrorId := 17
def arrayId := IteratorFrom.initial.nodes.length
def globalId := arrayId + 1

def globalObject : Object :=
  {prototype := some root,properties := [(key "Iterator",hidden iterCtor),
    (key "TypeError",hidden typeErrorId),(key "Array",hidden arrayId)]}

def home : Memory :=
  let array := IteratorTrace.arrayObject.put (key "values") (hidden valuesFn)
  let h := IteratorFrom.initial.setNode arrayProto array
  {h with nodes := h.nodes ++ [ctorObject arrayProto (some IteratorShape.functionProto),globalObject]}

def shift (id : ObjectId) := home.nodes.length + id

def Side.atId : Side → ObjectId → ObjectId
  | .main,id => id
  | .guest,id => shift id

def Side.global (r : Side) := r.atId globalId
def Side.error (r : Side) := r.atId typeErrorId
def Side.iterator (r : Side) := r.atId iterCtor
def Side.prototype (r : Side) := r.atId iterProto
def Side.method (r : Side) (m : Method) := r.atId m.id

def relocate : V → V
  | .object id => .object (shift id)
  | v => v

def copyDescriptor : Descriptor → Descriptor
  | .data v w e c => .data (relocate v) w e c
  | .accessor g s e c => .accessor (g.map shift) (s.map shift) e c

def entries (xs : List (Key × Descriptor)) :=
  xs.map (fun x => (x.1,copyDescriptor x.2))

def copyObject (o : Object) : Object :=
  {o with prototype := o.prototype.map shift, properties := entries o.properties}

def initial : Memory := {home with nodes := home.nodes ++ home.nodes.map copyObject}

def node (xs : List Object) (i : ObjectId) := (Heap.mk xs ()).node i

theorem left_node {xs : List Object} {i : ObjectId} {o : Object}
    (found : node xs i = some o) (ys : List Object) : node (xs ++ ys) i = some o := by
  induction xs generalizing i with
  | nil => cases i <;> cases found
  | cons x xs ih =>
    cases i with
    | zero => exact found
    | succ j => exact ih (i := j) found

theorem right_node (xs ys : List Object) (i : ObjectId) :
    node (xs ++ ys) (xs.length+i) = node ys i := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons x xs ih => rw [List.length_cons,Nat.succ_add]; exact ih

theorem copy_node (xs : List Object) (i : ObjectId) :
    node (xs.map copyObject) i = (node xs i).map copyObject := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ j => exact ih j

theorem paired {i o} (found : home.node i = some o) :
    initial.node i = some o ∧ initial.node (shift i) = some (copyObject o) := by
  refine ⟨left_node (xs := home.nodes) found _,?_⟩
  change node (home.nodes ++ home.nodes.map copyObject) (home.nodes.length+i) = _
  rw [right_node,copy_node,show node home.nodes i = some o from found]
  rfl

theorem same_keys (xs : List (Key × Descriptor)) :
    (entries xs).map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.1 :: (entries xs).map Prod.fst = x.1 :: xs.map Prod.fst
    rw [ih]

theorem domains {i j : ObjectId} (inside : i < home.nodes.length) : i ≠ shift j :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le inside (Nat.le_add_right ..))

theorem relocated (r : Side) (i j : ObjectId) : r.atId i = r.atId j ↔ i = j := by
  cases r with
  | main => exact Iff.rfl
  | guest => exact ⟨Nat.add_left_cancel,fun h => congrArg shift h⟩

theorem distinct (a b : Side) : a.error = b.error ↔ a = b := by
  cases a <;> cases b <;> decide

theorem type_error :
    IteratorPlan.initial.extra.errors.lookup "TypeError" = some typeErrorId ∧
    Side.main.error ≠ Side.guest.error := ⟨rfl,by decide⟩

def owner (id : ObjectId) : Side := if id < home.nodes.length then .main else .guest

theorem method_home (r : Side) (m : Method) : owner (r.method m) = r := by
  cases r <;> cases m <;> rfl

def globalRead (h : Memory) (side : Side) (name : String) (id : ObjectId) :=
  decide (staticRead h side.global (key name) = some (.object id))

def GlobalRead (h : Memory) (side : Side) (name : String) (id : ObjectId) :=
  ∀ op : Calls Cell, Get op h side.global (key name) (.object side.global) h.nodes.length
    (.normal (.object id),h)

theorem global_read {h side name id} (ok : globalRead h side name id = true) :
    GlobalRead h side name id := static_get (of_decide_eq_true ok)

def prototypeRead (h : Memory) (r : Side) : Bool :=
  globalRead h r "Iterator" r.iterator &&
    decide (staticRead h r.iterator (key "prototype") = some (.object r.prototype))

def PrototypeRead (h : Memory) (r : Side) :=
  GlobalRead h r "Iterator" r.iterator ∧ ∀ op : Calls Cell,
    Get op h r.iterator (key "prototype") (.object r.iterator) h.nodes.length
      (.normal (.object r.prototype),h)

theorem prototype_read {h r} (ok : prototypeRead h r = true) : PrototypeRead h r := by
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨global_read first,static_get (of_decide_eq_true second)⟩

def values (h : Memory) (xs : List Datum) : Option (ObjectId × Memory) := do
  let (.normal (.object a),t) := IteratorTrace.array h (xs.map (fun d => some (.primitive d)))
    | none
  guard (decide (staticRead t a (key "values") = some (.object valuesFn)))
  let (.object i,u) := IteratorStream.create t IteratorStream.listProto xs | none
  return (i,u)

def Source (h : Memory) (xs : List Datum) (i : ObjectId) (u : Memory) :=
  ∃ a t, IteratorTrace.array h (xs.map (fun d => some (.primitive d))) =
    (.normal (.object a),t) ∧
    (∀ op : Calls Cell, Get op t a (key "values") (.object a) t.nodes.length
      (.normal (.object valuesFn),t)) ∧
    IteratorStream.create t IteratorStream.listProto xs = (.object i,u) ∧
    t.node i = none ∧ u.node i = some {prototype := some IteratorStream.listProto} ∧
    (IteratorTrace.data u).sequences.lookup i = some xs

theorem source {h xs i u} (ok : values h xs = some (i,u)) : Source h xs i u := by
  unfold values at ok
  split at ok
  next allocated =>
    obtain ⟨_,seen,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next made =>
      cases rest
      obtain ⟨j,eq,unused,node,sequence⟩ := IteratorStream.created made
      cases eq
      exact ⟨_,_,allocated,static_get (of_decide_eq_true (GeneratorMeta.guarded seen)),made,
        unused,node,sequence⟩
    · cases rest
  · cases ok

end JsProof.Test262.IteratorRealms
