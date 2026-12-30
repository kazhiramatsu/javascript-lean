import Test262TemporalFieldCopy

/-!
Allocate only the successor when a previously bound fields object is reused. The receiver, previous results and original argument survive each new update.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationReuse
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalRelations (Bound Declare Initialized Pending)
open TopLevel (Env)
open TemporalFieldCopy (Bag Stored Collected Changed Receiver Home build order realm site change)

/- An existing argument is passed by identity. There is no allocation
of a second property bag at the call site. -/
structure Borrowed (strict : Bool) (w : World S) (i : ObjectId) (x : Payload)
    (b : ObjectId) (xs : Bag) (j : ObjectId) (y : Payload) (t : World S) : Prop where
  method : TemporalBuiltin.Resolved strict w.heap realm.root realm.fn (site x.family).target
  member : TemporalInvalid.MemberLookup realm (site x.family) w i
  enters : TemporalInvalid.Enters (site x.family) w i [.object b]
  argument : Stored realm xs b w
  reads : Collected w b xs (order x.family)
  prepared : TemporalFieldCopy.Allowed x.family xs
  changed : Changed xs x y
  created : w.Created realm.prototype y j t
  distinct : j ≠ i ∧ j ≠ b
  ready : Receiver t j y
  retained : Receiver t i x
  stable : Stored realm xs b t
  frame : w.extendsHeap t

variable {S : Type} {w t u z : World S} {i j b : ObjectId}
  {xs : Bag} {x y : Payload} {strict : Bool} {env f : Env} {source : Key}

theorem stored (h : Stored realm xs b w) (ext : w.extendsHeap t) : Stored realm xs b t :=
  ⟨(ext.2 _ _ h.1).1,(ext.2 _ _ h.1).2.trans h.2⟩

theorem apart {o} (node : w.heap.node b = some o) (missing : w.heap.node j = none) : j ≠ b := by
  intro eq
  subst j
  rw [node] at missing
  contradiction

theorem borrow (strict : Bool) (h : Receiver w i x) (arg : Stored realm xs b w)
    (ok : change x xs = some y) : ∃ j t, Borrowed strict w i x b xs j y t := by
  obtain ⟨checked,edit⟩ := TemporalFieldCopy.changed ok
  obtain ⟨j,t,_,made⟩ := World.created w realm.prototype edit.result.2
  have wt := made.2.2.2.2.2.2
  have live := h.live.more wt
  rw [← edit.result.1] at live
  have result : Receiver t j y :=
    ⟨live,⟨y,made.2.2.2.1,rfl,edit.result.2,made.2.2.1⟩,made.2.2.2.1⟩
  obtain ⟨_,_,_,_,node⟩ := h.ready
  exact ⟨_,_,⟨h.live.method.resolved strict,h.ready.method h.live.method rfl,
    TemporalInvalid.enters h.ready _,arg,TemporalFieldCopy.collect arg h.live.clear _,checked,edit,
    made,⟨apart node made.2.1,apart arg.1 made.2.1⟩,result,h.more wt,stored arg wt,wt⟩⟩

/-- An old result remains accessible and cannot be returned again. -/
theorem distinct {b' xs' j' y'} (first : Borrowed strict w i x b xs j y t)
    (second : Borrowed strict t i x b' xs' j' y' z) :
    j' ≠ j ∧ Receiver z j y := by
  obtain ⟨_,_,_,_,node⟩ := first.ready.ready
  exact ⟨apart node second.created.2.1,first.ready.more second.frame⟩

end JsProof.Test262.TemporalDurationReuse
