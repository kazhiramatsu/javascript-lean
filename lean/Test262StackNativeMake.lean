import Test262StackNativePrepare

/-!
Call and construction both select the intrinsic constructor for the standard newTarget. Pair creation is sequential. The second result is strictly fresher than the first and retains the first result's data and lookup path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackNative
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

def target (useNew : Bool) (k : ErrorIdentity.Kind) : ObjectId :=
  let f := Target.here.ctor k
  (if useNew then some f else none).getD f

theorem target_default (useNew : Bool) (k : ErrorIdentity.Kind) :
    target useNew k = Target.here.ctor k := by cases useNew <;> rfl

def atPrototype (k : ErrorIdentity.Kind) := Target.here.proto k
def reads (k : ErrorIdentity.Kind) := if k = .basic .error then 2 else 3

theorem prototype_chain (ready : Frame h) (k : ErrorIdentity.Kind) :
    Search h (atPrototype k) key (reads k-1) (some ⟨home,Realm.local_.desc⟩) := by
  cases k with
  | basic f => cases f <;> exact ready.find _
  | aggregate =>
    have n : h.node (atPrototype .aggregate) =
        some (Target.here.prototypeObject .aggregate) := ready.keeps _ _ rfl
    exact .parent n rfl rfl (ready.find .error)
  | suppressed =>
    have n : h.node (atPrototype .suppressed) =
        some (Target.here.prototypeObject .suppressed) := ready.keeps _ _ rfl
    exact .parent n rfl rfl (ready.find .error)

theorem attached (a : Args) (n : Nat) :
    (a.object n).prototype = some (atPrototype a.kind) ∧
    (a.object n).own (varKey "message") = some (StackProbe.data sample) ∧
    (a.object n).own key = none := by cases a <;> exact ⟨rfl,rfl,rfl⟩

structure Born (h : Store) (k : ErrorIdentity.Kind) (useNew : Bool)
    (i : ObjectId) (t : Store) : Prop where
  input : ∃ a u, Prepared h a u ∧ a.kind = k ∧
    Get unused u (target useNew k) prototypeKey (.object (target useNew k)) 1
      (.normal (.object (atPrototype k)),u) ∧ Consumed u a t ∧
    i = u.nodes.length ∧ t = post u a ∧ t.node i = some (a.object (i+1))
  fresh : h.nodes.length ≤ i ∧ i < t.nodes.length
  keeps : Extends h t
  frame : Frame t
  marked : isError t (.object i) = true
  chain : Search t i key (reads k) (some ⟨home,Realm.local_.desc⟩)

theorem born (ready : Frame h) (k : ErrorIdentity.Kind) (useNew : Bool) :
    ∃ i t, Born h k useNew i t := by
  obtain ⟨a,u,prepared,rfl,base,earlier⟩ := available ready k
  let obj := a.object (u.nodes.length+1)
  let v := (place u true obj).2
  have n : v.node u.nodes.length = some obj := ErrorIdentity.place_node _ _ _
  have later : Extends v (post u a) := appended _ _
  have node := later.keeps _ _ n
  have final : Frame (post u a) := by
    have made := base.placed true obj
    cases a with
    | one => exact made.placed _ _
    | _ => exact made
  refine ⟨u.nodes.length,post u a,⟨⟨a,u,prepared,rfl,?_,consumed prepared,rfl,rfl,node⟩,
    ⟨earlier.size,Heap.node_lt node⟩,earlier.trans ((Extends.add u true obj).trans later),final,
    (later.brand _ (Heap.node_lt n)).trans (base.live.fresh true obj),?_⟩⟩
  · rw [target_default];exact (corePrototypes base _).1
  · have path := Search.parent node (attached a _).2.2 (attached a _).1 (prototype_chain final a.kind)
    have len : reads a.kind-1+1 = reads a.kind := by
      unfold reads
      split <;> rfl
    rw [len] at path
    exact path

structure Pair (h : Store) (k : ErrorIdentity.Kind) (i j : ObjectId) (t : Store) : Prop where
  first : ∃ u, Born h k true i u ∧ Born u k false j t
  distinct : i < j
  keeps : Extends h t
  frame : Frame t

theorem createPair (ok : Frame h) (k : ErrorIdentity.Kind) : ∃ i j t, Pair h k i j t := by
  obtain ⟨i,u,x⟩ := born ok k true
  obtain ⟨j,v,y⟩ := born x.frame k false
  exact ⟨i,j,v,⟨⟨u,x,y⟩,Nat.lt_of_lt_of_le x.fresh.2 y.fresh.1,x.keeps.trans y.keeps,y.frame⟩⟩

end JsProof.Test262.StackNative
