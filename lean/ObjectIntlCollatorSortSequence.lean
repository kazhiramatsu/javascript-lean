import ObjectArraySortRepeat
import ObjectIntlCollatorSortPair
import ObjectIntlCollatorSortCall

/-!
Sort one full slice, then sort the same original array repeatedly.
The reference survives every write to the array. The sort is stable even on
repeated equal keys. Only agreement on signs on the actual input is needed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorSort
open ArraySort ArraySort.Dense
open ArrayCallback.Dense (buffer)
variable {S : Type} {d xs ys : List Value} {o : Order} {h t : Heap S}
  {i ref : Nat} {rounds : List Order}

inductive Many (call : Calls S) (fn i ref : Nat) (d ys : List Value) :
    List Order → List Value → Heap S → Heap S → Prop where
  | done {h : Heap S} {xs : List Value} : Many call fn i ref d ys [] xs h h
  | cons {p us} {u t h : Heap S} {xs : List Value} :
    CallsAs p d → Sorted p d xs ys →
    (∀ zs, Sorted p d xs zs → zs = ys) →
    Executes (ops call fn (key p d)) h (request i fn) (.normal (.object i),u) xs.length →
    Observations call u i ys → Observations call u ref ys →
    Many call fn i ref d ys us ys u t →
    Many call fn i ref d ys (p::us) xs h t

theorem many (call : Calls S) (fn : Nat) (inputs : Inputs d)
    (source : View h i xs) (expected : View h ref ys) (different : i ≠ ref)
    (perm : xs.Perm d) (first : Sorted o d xs ys)
    (agree : ∀ p ∈ rounds, Agrees o p d) :
    ∃ t, Many call fn i ref d ys rounds xs h t ∧ View t ref ys := by
  induction rounds generalizing xs h with
  | nil => exact ⟨_,.done,expected⟩
  | cons p ps ih =>
    have chosen := transfer first perm (agree _ (.head _))
    obtain ⟨t,step,next,frame⟩ := execute call fn source chosen
    have keep := expected.keep (frame.1 ref (fun eq => different eq.symm))
    obtain ⟨u,rest,after⟩ := ih next keep ((Ordered.perm first).trans perm)
      (Ordered.idempotent first) (fun q hq => agree q (.tail _ hq))
    exact ⟨u,.cons (callsAs p inputs) chosen (fun _ got => Ordered.unique got chosen)
      step (next.reads call) (keep.reads call) rest,after⟩

structure Sequence (call : Calls S) (proto init fn i : Nat) (o : Order) (d ys : List Value)
    (rounds : List Order) (h t : Heap S) : Prop where
  source : Observations call h i d
  distinct : i ≠ h.nodes.length
  copied : Observations call (copy proto h d) h.nodes.length d
  sorted : Sorted o d d ys
  order : CallsAs o d
  steps : ∃ u, Executes (ops call init (key o d)) (copy proto h d)
    (request h.nodes.length init) (.normal (.object h.nodes.length),u) d.length ∧
    Many call fn i h.nodes.length d ys rounds d u t
  reference : Observations call t h.nodes.length ys

theorem sequence (call : Calls S) (proto init fn : Nat)
    (inputs : Inputs d) (source : View h i d) (agree : ∀ p ∈ rounds, Agrees o p d) :
    ∃ ys t, Sequence call proto init fn i o d ys rounds h t := by
  obtain ⟨obj,node,_⟩ := source.shape.2
  have diff : i ≠ h.nodes.length := Nat.ne_of_lt (Heap.node_lt node)
  have src : View (copy proto h d) i d :=
    source.keep ((Heap.allocate_preserves node _).trans node.symm)
  have dst : View (copy proto h d) h.nodes.length d :=
    bufferView (proto:=some proto) (Heap.node_allocate _ _) source.shape.1
  obtain ⟨ys,first⟩ := existsSort o d d
  obtain ⟨u,step,sorted,frame⟩ := execute call init dst first
  have still := src.keep (frame.1 i diff)
  obtain ⟨t,all,ref⟩ := many call fn inputs still sorted diff (.refl _) first agree
  exact ⟨ys,t,source.reads call,diff,dst.reads call,first,callsAs o inputs,⟨u,step,all⟩,
    ref.reads call⟩

end JsProof.Objects.Intl.CollatorSort
