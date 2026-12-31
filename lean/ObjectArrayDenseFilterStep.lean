import ObjectArrayDenseFilterCreate
import ObjectArrayCallbackTrace

/-!
Pure value callbacks still receive the original index and source as
the second and third arguments. The write index advances exactly when
ToBoolean of the return value is true. Copy the input, not the Boolean.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.ArrayCallback.DenseFilter
open Arrays (maxLength)
open Dense (buffer)
open DenseMap (create ops)
variable {S : Type} {h t : Heap S} {i r k j : Nat} {p : Option ObjectId}
  {xs : List Value} {x : Value}

def request (i fn : ObjectId) : Request := ⟨.filter,.object i,.object fn,none⟩
def loop (call : Calls S) (i fn r : ObjectId) (f : Value → Value) (p : Option ObjectId)
    (n : Nat) : Loop S := ⟨ops call fn f p,request i fn,i,n,some r⟩

def cursor (j : Nat) : Progress := {outputIndex:=j}
def keep (f : Value → Value) (x : Value) := truth (f x)

theorem prepared (call : Calls S) (fn : ObjectId) (f : Value → Value)
    (node : h.node i = some (buffer p xs)) (bound : xs.length ≤ maxLength) :
    prepare (ops call fn f p) h (request i fn) =
      some (.normal (loop call i fn h.nodes.length f p xs.length),
        (h.allocate (Arrays.build p 0 [])).2) := by
  have got : (ops call fn f p).base.get h i Assign.lengthKey =
      some (.normal (indexValue xs.length),h) :=
    (Dense.data call node (key := Assign.lengthKey) (x := indexValue xs.length)
      (w:=true) (e:=false) (c:=false) rfl).2
  have cast : (ops call fn f p).base.convert h (indexValue xs.length) =
      some (.normal (ArraySearch.truncate (.ofNat xs.length)),h) := rfl
  rw [captured (i:=i) (t:=h) rfl got cast,ArraySearch.length_nat (Nat.le_trans bound (by decide))]
  exact species (decide_eq_true rfl) (count:=0) rfl rfl

theorem tick (call : Calls S) (fn : ObjectId) (f : Value → Value)
    (node : h.node i = some (buffer p xs)) (bound : xs.length ≤ maxLength)
    (idx : k < xs.length) (hit : Arrays.slot (xs.map some) k = some x) (r j)
    (u : Heap S) (m : Nat)
    (out : (if keep f x then create h r j x else some (.normal (),h)) = some (.normal (),u))
    (pos : (if keep f x then j+1 else j) = m) :
    (loop call i fn r f p xs.length).tick h (cursor j) k =
      some ⟨Dense.event i fn k x,.normal (.more (cursor m)),u⟩ := by
  have offset : (loop call i fn r f p xs.length).window.index k = k := Nat.zero_add _
  have loaded : (loop call i fn r f p xs.length).probe h k = some (.normal (some x),h) :=
    Dense.slot call fn (fun _ => true) node bound idx hit
  have invoke : (ops call fn f p).invoke h ⟨.object fn,.undef,[x,indexValue k,.object i]⟩ =
      some (.normal (f x),h) := ite_eq_left rfl
  apply tick_iff.mpr
  rw [offset]
  refine ⟨_,loaded,?_,rfl⟩
  change (loop call i fn r f p xs.length).present h (cursor j) k x = _
  rw [callback_returns (call:=⟨.object fn,.undef,[x,indexValue k,.object i]⟩) rfl invoke]
  split at out
  next yes =>
    rw [ite_eq_left yes] at pos
    subst m
    rw [selected rfl rfl yes]
    change (create h r j x).map _ = _
    rw [out];rfl
  next no =>
    rw [ite_eq_right no] at pos
    subst m
    cases out
    exact rejected rfl (Bool.eq_false_iff.mpr no)

end JsProof.Objects.ArrayCallback.DenseFilter
