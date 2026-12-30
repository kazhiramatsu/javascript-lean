import ObjectArrayDenseMapCreate

/-!
A map callback still receives three arguments. The function parameter
describes a pure callback that only uses the value, ignoring both extras.
Capture length before allocating the target or reading the first element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.ArrayCallback.DenseMap
open Arrays (maxLength)
open Dense (buffer)
variable {S : Type} {h t : Heap S} {i r k n : Nat} {p : Option ObjectId}
  {xs : List Value} {x : Value}

def ops (call : Calls S) (fn : ObjectId) (f : Value → Value) (p : Option ObjectId) : Ops S where
  base := Dense.base call
  callable _ v := decide (v = .object fn)
  invoke h req := match req.args with
    | [x,_,_] => if req.callback = .object fn then some (.normal (f x),h) else none
    | _ => none
  allocate h _ n := some (.normal h.nodes.length,(h.allocate (Arrays.build p n [])).2)
  create := create

def request (i fn : ObjectId) : Request := ⟨.map,.object i,.object fn,none⟩
def loop (call : Calls S) (i fn r : ObjectId) (f : Value → Value) (p : Option ObjectId)
    (n : Nat) : Loop S := ⟨ops call fn f p,request i fn,i,n,some r⟩

theorem prepared (call : Calls S) (fn : ObjectId) (f : Value → Value)
    (node : h.node i = some (buffer p xs)) (bound : xs.length ≤ maxLength) :
    prepare (ops call fn f p) h (request i fn) =
      some (.normal (loop call i fn h.nodes.length f p xs.length),
        (h.allocate (Arrays.build p xs.length [])).2) := by
  have found := (Dense.data call node (key := Assign.lengthKey) (x := indexValue xs.length)
    (w := true) (e := false) (c := false) rfl).2
  have got : (ops call fn f p).base.get h i Assign.lengthKey =
      some (.normal (indexValue xs.length),h) := found
  have cast : (ops call fn f p).base.convert h (indexValue xs.length) =
      some (.normal (ArraySearch.truncate (.ofNat xs.length)),h) := rfl
  rw [captured (i := i) (t := h) rfl got cast,
    ArraySearch.length_nat (Nat.le_trans bound (by decide))]
  exact species (decide_eq_true rfl) (count:=xs.length) rfl rfl

theorem tick (call : Calls S) (fn : ObjectId) (f : Value → Value)
    (node : h.node i = some (buffer p xs)) (bound : xs.length ≤ maxLength)
    (idx : k < xs.length) (hit : Arrays.slot (xs.map some) k = some x)
    (made : create h r k (f x) = some (.normal (),t)) :
    (loop call i fn r f p xs.length).tick h {} k =
      some ⟨Dense.event i fn k x,.normal (.more {}),t⟩ := by
  have offset : (loop call i fn r f p xs.length).window.index k = k := Nat.zero_add _
  have loaded : (loop call i fn r f p xs.length).probe h k = some (.normal (some x),h) :=
    Dense.slot call fn (fun _ => true) node bound idx hit
  have invoke : (ops call fn f p).invoke h ⟨.object fn,.undef,[x,indexValue k,.object i]⟩ =
      some (.normal (f x),h) := ite_eq_left rfl
  apply tick_iff.mpr
  rw [offset]
  refine ⟨_,loaded,?_,rfl⟩
  change (loop call i fn r f p xs.length).present h {} k x = _
  rw [callback_returns (call:=⟨.object fn,.undef,[x,indexValue k,.object i]⟩) rfl invoke]
  change (create h r k (f x)).map _ = _
  rw [made]
  rfl

end JsProof.Objects.ArrayCallback.DenseMap
