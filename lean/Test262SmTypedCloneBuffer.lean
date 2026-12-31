import Test262SmTypedCloneBuild

/-!
One output realm allocates ten fresh intrinsic ArrayBuffers on the ten native copy routes. Every prior buffer and even an adversarial constructor or species descriptor survives every iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedClone
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)


open SpeciesConstructor (ctorKey)
open TypedCtorCopy (makeBuffer buffer base)

-- The receiving realm always owns the intrinsic buffer prototype. The
-- projection can also contain an arbitrary foreign graph or source hook.
def Here (h : Store) := h.node 1 = some base

structure Born (w : Witness) (e : Element) (h t : Store) : Prop where
  allocated : makeBuffer w e h = some (h.nodes.length,t)
  fresh : h.node h.nodes.length = none
  live : t.node h.nodes.length = some buffer
  grows : t.nodes.length = h.nodes.length+1
  kept : ∀ i o, h.node i = some o → t.node i = some o
  proto : ∀ realm, Lineage.objectGet realm t (.object h.nodes.length) =
    some (.normal (.object 1),t)
  constructor : ∀ call : Calls Unit,
    Get call t h.nodes.length ctorKey (.object h.nodes.length) 2 (.normal (.object 4),t)
  onPrototype : ∀ call : Calls Unit,
    Get call t 1 ctorKey (.object 1) 1 (.normal (.object 4),t)

theorem born {w e n} {h : Store} (shape : Shape w e n) (here : Here h) :
    Born w e h (h.allocate buffer).2 := by
  have own := h.node_allocate buffer
  have inherited := Heap.allocate_preserves here buffer
  refine ⟨TypedCtorCopy.independent shape.initialized h,h.allocate_fresh buffer,own,
    List.length_append,fun _ _ hit => Heap.allocate_preserves hit buffer,?_,?_,?_⟩
  · intro realm
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨_,own,rfl⟩
  · exact fun _ => ⟨_,.parent own rfl rfl (.own inherited rfl),.data (w:=true) (e:=false) (c:=true)⟩
  · exact fun _ => ⟨_,.own inherited rfl,.data (w:=true) (e:=false) (c:=true)⟩

def Once (xs : Payload) (src : Element) (c : Ctor) (h t : Store) :=
  SmTypedShell.Bound c ∧ FromCells src c.element xs ∧ Born (record src xs) c.element h t

structure Batch (src : Element) (xs : Payload) (h t : Store) : Prop where
  destination : SmTypedShell.Loop .native (Once xs src) h t
  count : t.nodes.length = h.nodes.length+10
  frame : ∀ i o, h.node i = some o → t.node i = some o

theorem batch {a g xs} {h : Store} (ok : Accepted xs)
    (hit : a ∈ roster g) (here : Here h) : ∃ t, Batch a.element xs h t := by
  have make : ∀ cs : List Ctor, (∀ c ∈ cs, c ∈ roster .native) →
      ∀ h, Here h → ∃ t, SmTypedLoop.Visits (Once xs a.element) cs h t ∧
        t.nodes.length = h.nodes.length+cs.length ∧
        ∀ i o, h.node i = some o → t.node i = some o := by
    intro cs
    induction cs with
    | nil => exact fun _ s _ => ⟨s,.done,rfl,fun _ _ link => link⟩
    | cons c cs ih =>
      intro eligible s good
      have initialized := constructed ok hit (eligible c (.head _))
      have step := born initialized.shape good
      obtain ⟨t,later,size,frame⟩ :=
        ih (fun x hx => eligible x (.tail _ hx)) _ (step.kept _ _ good)
      refine ⟨t,.more ⟨SmTypedShell.bound _,initialized,step⟩ later,?_,
        fun i o link => frame _ _ (step.kept i o link)⟩
      rw [size,step.grows,List.length_cons,Nat.add_right_comm,Nat.add_assoc]
  obtain ⟨t,walk,size,fixed⟩ := make _ (fun _ member => member) h here
  exact ⟨t,SmTypedShell.loop_iff.mpr walk,size,fixed⟩

end JsProof.Test262.SmTypedClone
