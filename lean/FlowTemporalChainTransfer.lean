import FlowTemporalChainCanonical

/-!
Replay the allocation and assignment calculation under a change
to unobserved metadata at the end of enumeration. Every successful
step fixes the next receiver, calendar map, object heap and globals.
Its symbol supply is inherited from the incoming world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

theorem transfer_step (ok : Pass (step strict r p original src x id v e j z f) w a t b)
    (eq : w.heap = u.heap) :
    ∃ m, perform strict r p x v e u a = some (j,z,f,m,b) ∧ t.heap = m.heap ∧
      t.symbol = w.symbol ∧ m.symbol = u.symbol := by
  obtain ⟨call,write,_,_,_,rfl⟩ := step_iff.mp ok
  obtain ⟨_,mid,bag,_,invoke,new⟩ := call.invoke
  have same := bag.made.2.2
  subst mid
  have trace : Pass (TemporalWith.change p v x.edit.input z skip) w a w a :=
    TemporalWith.change_iff.mpr ⟨call.updated,skip_iff.mpr ⟨rfl,rfl⟩⟩
  obtain ⟨no,built⟩ := TemporalWith.change_determined trace
  let mid := TemporalWith.bagWorld r (TemporalMerge.property x.edit.input) u
  let out := mid.push {prototype := some (r.prototype (z.payload p.kind).family)}
    (some (z.payload p.kind))
  have heaps : (TemporalWith.bagWorld r (TemporalMerge.property x.edit.input) w).heap = mid.heap :=
    congrArg (fun h => (h.allocate
      (TemporalTypes.build r.base (TemporalMerge.bag (TemporalMerge.property x.edit.input)))).2) eq
  have hit : mid.create r.prototype (z.payload p.kind) = some (j,out) := by
    rw [World.create,ite_eq_left new.1,creation_id invoke]
    rw [← heaps]
    rfl
  refine ⟨out,?_,?_,?_,rfl⟩
  · rw [perform,no]
    exact Assign.bind_some_iff.mpr ⟨_,built,Assign.bind_some_iff.mpr
      ⟨(j,out,_),Assign.bind_some_iff.mpr ⟨_,hit,rfl⟩,Assign.bind_some_iff.mpr
        ⟨_,write.assign,rfl⟩⟩⟩
  · rw [World.create,ite_eq_left new.1] at invoke
    rw [← (Prod.mk.inj (Option.some.inj invoke)).2]
    exact congrArg (fun h => (h.allocate {prototype := some (r.prototype (z.payload p.kind).family)}).2)
      heaps
  · rw [World.create,ite_eq_left new.1] at invoke
    rw [← (Prod.mk.inj (Option.some.inj invoke)).2]
    rfl

theorem transfer_segment
    (ok : Pass (segment strict r p original src xs id v e j z f) w a t b)
    (eq : w.heap = u.heap) :
    ∃ m, journey strict r p xs id v e u a = some (j,z,f,m,b) ∧ t.heap = m.heap ∧
      t.symbol = w.symbol ∧ m.symbol = u.symbol := by
  induction xs generalizing id v e w a u with
  | nil =>
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩ := check_iff.mp ok
    exact ⟨u,rfl,eq,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨k,one⟩ := choose_iff.mp ok
    obtain ⟨y,one⟩ := choose_iff.mp one
    obtain ⟨g,one⟩ := choose_iff.mp one
    obtain ⟨d,l,act,tail⟩ := seq_iff.mp one
    obtain ⟨v',out,matchHeap,sym,other⟩ := transfer_step act eq
    obtain ⟨m,suffix,same,fromOld,fromNew⟩ := ih tail matchHeap
    exact ⟨m,Assign.bind_some_iff.mpr ⟨_,out,suffix⟩,same,fromOld.trans sym,fromNew.trans other⟩

end JsProof.Test262.TemporalChainComposition
