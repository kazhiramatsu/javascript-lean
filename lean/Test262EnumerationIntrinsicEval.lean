import Test262EnumerationIntrinsicHeap

/-! Object.values / entries use EnumerableOwnProperties. The plural
descriptor operation visits own keys and materializes descriptor objects.
Only a surrounding Object.keys call consults the public keys binding. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerationIntrinsic
open Objects
open DescriptorScripts (V root)
open BoundInvocation (key)
open Values (Datum)

inductive Argument where
  | scalar (v : Datum)
  | object (xs : List (String × Datum))
  deriving Repr, Lean.ToExpr

def argument (h : World) : Argument → V × World
  | .scalar d => (.primitive d,h)
  | .object xs =>
    let (i,t) := h.allocate
      {prototype := some root, properties := xs.map fun (x,v) => (key x,.fresh (.primitive v))}
    (.object i,t)

def object (h : World) : V → Option Object
  | .object i => h.node i
  | x => Assign.wrapper (fun _ => some root) x

def collect (h : World) (k : Objects.Enumerate.Kind) (v : V) :
    Option (ObjectId × World) := do
  let r ← Objects.Enumerate.run ops h (.enumerable k) v
  let .normal i := r.result | none
  return (i,r.heap)

def Collected (h : World) (k : Objects.Enumerate.Kind) (v : V)
    (i : ObjectId) (t : World) : Prop :=
  ∃ r, Objects.Enumerate.Enumerates ops h (.enumerable k) v r ∧
    Objects.Enumerate.ResultArray ops r i ∧ r.result = .normal i ∧ r.heap = t

theorem collected {h k v i t} (ok : collect h k v = some (i,t)) :
    Collected h k v i t := by
  obtain ⟨r,exec,rest⟩ := Assign.bind_some_iff.mp ok
  have ran := Objects.Enumerate.run_iff.mp exec
  split at rest
  · next j result =>
    cases rest
    exact ⟨r,ran,ran.array result,result,rfl⟩
  · cases rest

def measure (h : World) (m : Method) (v : V) : Option (ObjectId × World) :=
  match m with
  | .keys => collect h .keys v
  | .entries => collect h .entries v
  | .values => collect h .values v
  | .descriptors => do
    let (id,t) ← DescriptorMirror.copy h (← object h v)
    collect t .keys (.object id)
  | .descriptor => none

def Measured (h : World) (m : Method) (v : V) (i : ObjectId) (t : World) : Prop :=
  match m with
  | .keys => Collected h .keys v i t
  | .entries => Collected h .entries v i t
  | .values => Collected h .values v i t
  | .descriptors => ∃ o j u, object h v = some o ∧ DescriptorMirror.Assembled h o j u ∧
      Collected u .keys (.object j) i t
  | .descriptor => False

theorem measured {h m v i t} (ok : measure h m v = some (i,t)) :
    Measured h m v i t := by
  cases m with
  | keys | entries | values => exact collected ok
  | descriptors =>
    obtain ⟨o,box,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨j,u⟩,done,final⟩ := Assign.bind_some_iff.mp rest
    exact ⟨o,j,u,box,DescriptorMirror.copy_iff.mp done,collected final⟩
  | descriptor => cases ok

def genuine (h : World) (m : Method) : Bool :=
  (resolve h m).any (Properties.same (.object m.index))

theorem genuine_target {h m} (ok : genuine h m = true) : Resolved h m (.object m.index) := by
  unfold genuine at ok
  cases eq : resolve h m with
  | none => rw [eq] at ok; cases ok
  | some v =>
    rw [eq] at ok
    cases (Properties.same_iff _ _).mp ok
    exact resolved eq

def requests : Method → List Method
  | .descriptors => [.keys,.descriptors]
  | m => [m]

def measureLength (h : World) (m : Method) (arg : Argument) : Option (V × World) := do
  guard ((requests m).all (genuine h))
  let (v,t) := argument h arg
  let (i,u) ← measure t m v
  return (← read u i Assign.lengthKey,u)

def Counted (h : World) (m : Method) (arg : Argument) (result : V) (out : World) :=
  (∀ method ∈ requests m, Resolved h method (.object method.index)) ∧
  ∃ v t i, argument h arg = (v,t) ∧ Measured t m v i out ∧ Reads out i Assign.lengthKey result

theorem counted {h m arg v u} (ok : measureLength h m arg = some (v,u)) :
    Counted h m arg v u := by
  obtain ⟨looked,rest⟩ := DescriptorScripts.guard_then.mp ok
  constructor
  · generalize requests m = xs at looked ⊢
    induction xs with
    | nil => intro m member; cases member
    | cons y ys ih =>
      obtain ⟨found,tail⟩ := Bool.and_eq_true_iff.mp looked
      intro m member
      cases member with
      | head => exact genuine_target found
      | tail _ more => exact ih tail m more
  · cases eq : argument h arg with
    | mk a t =>
      rw [eq] at rest
      obtain ⟨⟨i,w⟩,done,last⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨len,got,endEq⟩ := Assign.bind_some_iff.mp last
      cases endEq
      exact ⟨a,t,i,rfl,measured done,reads got⟩

end JsProof.Test262.EnumerationIntrinsic
