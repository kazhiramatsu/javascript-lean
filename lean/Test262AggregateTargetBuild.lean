import Test262AggregateTargetStart

/-!
Specialize IteratorToList to the pristine empty argument. After prototype selection there are no callbacks. The fresh error and distinct errors array can therefore be allocated with final descriptor images. The inherited read still routes through the selected parent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateTarget
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension)
open ErrorIdentity (Target prototypeKey place seed Ready)
open AggregateFields (Store V p ctor empty)

def instanceObject (h : Store) (v : V) :=
  ErrorIdentity.finalObject (choose v) (h.nodes.length+1) .aggregate
def created (h : Store) (v : V) := (place h true (instanceObject h v)).2
def output (h : Store) (v : V) := push (created h v) empty

structure Created (h : Store) (v : V) (a : ObjectId) : Prop where
  valid : Ready (output h v)
  prior : Extension h (output h v)
  fresh : h.node h.nodes.length = none
  marked : ErrorIdentity.isError (output h v) (.object h.nodes.length) = true
  node : (output h v).node h.nodes.length = some (instanceObject h v)
  source : (output h v).node a = some empty
  copy : (output h v).node (h.nodes.length + 1) = some empty
  different : a ≠ h.nodes.length + 1
  prototype : Lineage.direct (output h v) h.nodes.length = some (.normal (.object (choose v)),output h v)

theorem create {h : Store} (ok : Ready h) (arg : h.node a = some empty) (v : V) :
    Created h v a := by
  have ext := (Extension.add h true (instanceObject h v)).trans (.add (created h v) false empty)
  have fresh := ErrorIdentity.place_preserves false empty (ErrorIdentity.place_node h true (instanceObject h v))
  have n : (created h v).nodes.length = h.nodes.length + 1 := size h (instanceObject h v)
  have array := ErrorIdentity.place_node (created h v) false empty
  rw [n] at array
  have earlier : h.nodes.length < (created h v).nodes.length :=
    Heap.node_lt (ErrorIdentity.place_node h true (instanceObject h v))
  exact ⟨(ok.placed _ _).placed _ _,ext,h.allocate_fresh {},
    (ErrorIdentity.old_brand _ false empty earlier).trans (ok.live.fresh true _),
    fresh,ext.keeps _ _ arg,array,Nat.ne_of_lt (Nat.lt_succ_of_lt (Heap.node_lt arg)),
    Lineage.direct_iff.mpr ⟨_,fresh,rfl⟩⟩

def newId (h : Store) := (input h).nodes.length
def post (h : Store) (v : V) := output (input h) v

structure Constructed (h : Store) (x : Option Nat) (v : V) : Prop where
  setup : Supplied h x
  read : Read (input h) (sites h x) v
  chosen : Chosen v (choose v)
  result : Created (input h) v (wrapper h).nodes.length
  world : World (post h v) x
  kept : Extension h (post h v)

theorem construct {h : Store} (ok : World h x) (v : V) : Constructed h x v := by
  have supplied := supplied ok
  have made := create supplied.world.valid supplied.array v
  exact ⟨supplied,read supplied.link v,choose_iff.mp rfl,made,
    supplied.world.keep made.prior made.valid,supplied.extension.trans made.prior⟩

theorem inherited {h : Store} (ok : Constructed h (some n) (.object custom)) :
    let t := post h (.object custom)
    Get noGetters t (newId h) (varKey "x") (.object (newId h)) 2 (.normal (number n),t) :=
  ⟨_,.parent ok.result.node rfl rfl (.own (ok.world.property n rfl) (Object.own_put _ _ _)),.data⟩

end JsProof.Test262.AggregateTarget
