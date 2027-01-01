import FlowTemporalChainTransfer

/-!
The same transfer argument spans both rows. Final heap
observations, locals and the calendar map are independent of the
metadata choice. Hidden slots on newly enumerated arrays are not
claimed to be determined.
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

theorem transfer_row (ok : Pass (row strict r p xs name ref fields e g) w a t b)
    (eq : w.heap = u.heap) :
    ∃ m, rowImage strict r p xs name ref fields e u a = some (g,m,b) ∧
      t.heap = m.heap ∧ t.symbol = w.symbol ∧ m.symbol = u.symbol := by
  obtain ⟨f,i,v,y,assigned,chosen,_,made,new,_,_,run⟩ := (row_iff.mp ok).construct
  obtain ⟨j,more⟩ := choose_iff.mp (steps_iff.mpr run)
  obtain ⟨z,seg⟩ := choose_iff.mp more
  let next := u.push {prototype := some (r.prototype (v.payload p.kind).family)}
    (some (v.payload p.kind))
  have hit : u.create r.prototype (v.payload p.kind) = some (i,next) := by
    rw [World.create,ite_eq_left new.1,creation_id made,eq]
  rw [World.create,ite_eq_left new.1] at made
  have same := (Prod.mk.inj (Option.some.inj made)).2
  have h : y.heap = next.heap := by
    rw [← same]
    exact congrArg (fun x => (x.allocate {prototype := some (r.prototype (v.payload p.kind).family)}).2)
      eq
  obtain ⟨m,out,heap,left,right⟩ := transfer_segment seg h
  have old := congrArg World.symbol same.symm
  refine ⟨m,?_,heap,left.trans old,right⟩
  exact Assign.bind_some_iff.mpr ⟨_,assign_image (assign_iff.mpr assigned),
    Assign.bind_some_iff.mpr ⟨_,TemporalWith.proposed chosen,Assign.bind_some_iff.mpr
      ⟨(i,next,_),Assign.bind_some_iff.mpr ⟨_,hit,rfl⟩,Assign.bind_some_iff.mpr ⟨_,out,rfl⟩⟩⟩⟩

theorem transfer_remaining (ok : Pass (remaining strict r p xs e other extra g) w a t b)
    (eq : w.heap = u.heap) :
    ∃ m, remainingImage strict r p xs e other extra u a = some (g,m,b) ∧
      t.heap = m.heap ∧ t.symbol = w.symbol ∧ m.symbol = u.symbol := by
  cases remaining_iff.mp ok with
  | done => exact ⟨u,rfl,eq,rfl,rfl⟩
  | last ran => exact transfer_row (row_iff.mpr ran) eq

theorem transfer_rows (ok : Pass (rows strict r ctx id extra e g) w a t b)
    (eq : w.heap = u.heap) :
    ∃ m, rowImages strict r ctx id extra e u a = some (g,m,b) ∧
      t.heap = m.heap ∧ t.symbol = w.symbol ∧ m.symbol = u.symbol := by
  obtain ⟨f,steps⟩ := choose_iff.mp ok
  obtain ⟨d,l,first,second⟩ := seq_iff.mp steps
  obtain ⟨_,out,matchHeap,sym,other⟩ := transfer_row first eq
  obtain ⟨m,tail,same,fromOld,fromNew⟩ := transfer_remaining second matchHeap
  exact ⟨m,Assign.bind_some_iff.mpr ⟨_,out,tail⟩,same,fromOld.trans sym,fromNew.trans other⟩

theorem extra_symbol (ok : TemporalChain.Extra r p w other extra t) : t.symbol = w.symbol := by
  cases ok with
  | none => rfl
  | some args => rw [args.made.2.2]; rfl

theorem input_heap (ok : Pass (input r ctx i id extra) w a t b) :
    ∃ u, inputImage r ctx w = (i,id,extra,u) ∧ t.heap = u.heap ∧ u.symbol = w.symbol := by
  rw [input,capture_iff,after_iff,seq_iff] at ok
  obtain ⟨⟨u,l,make,more⟩,_⟩ := ok
  obtain ⟨equal,_⟩ := (collected (table_node make)).mp more
  rw [inputImage,literal_image make]
  refine ⟨_,rfl,equal,?_⟩
  have choose : (output r id extra u).symbol = u.symbol := by cases extra <;> rfl
  apply choose.trans
  obtain ⟨⟨_,_,bag,added,rfl,rfl⟩,_⟩ := literal_iff.mp make
  obtain ⟨_,_,rfl⟩ := bag.made
  have kept := extra_symbol added
  exact kept

theorem projection (ran : Pass (run strict r ctx g) w a t b) :
    ∃ m, canonical strict r ctx w a = some (g,m,b) ∧ t.heap = m.heap ∧ m.symbol = w.symbol := by
  obtain ⟨i,id,h,e,u,first,header,more,_⟩ := split_run.mp ran
  obtain ⟨v,initial,same,syms⟩ := input_heap first
  obtain ⟨m,final,unchanged,_,other⟩ := transfer_rows more same
  rw [canonical,initial]
  exact ⟨m,Assign.bind_some_iff.mpr ⟨e,header_image header,final⟩,unchanged,other.trans syms⟩

end JsProof.Test262.TemporalChainComposition
