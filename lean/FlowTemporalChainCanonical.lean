import FlowTemporalChainRun

/-!
Produce a representative run from the actual input, without
supplying environments, intermediate heaps or calendar tables. The
canonical program preserves the incoming symbol supply through all
pair and outer array allocations and through the date changes.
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

open TemporalChain (names scope Vars Stored)
open TemporalDay (Extension)
open TemporalMerge (Live)

def rowImages (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalChain.Program)
    (id : ObjectId) (extra : Option ObjectId) (e : Env) (w : World S) (a : Calendars) :
    Option (Env × World S × Calendars) := do
  let (f,m,l) ← rowImage strict r ctx.params ctx.changes "year2000" id ctx.first e w a
  remainingImage strict r ctx.params ctx.changes f ctx.other extra m l

theorem rows_image (ok : Pass (rows strict r ctx id extra e g) w a t b) :
    rowImages strict r ctx id extra e w a = some (g,t,b) := by
  obtain ⟨f,steps⟩ := choose_iff.mp ok
  obtain ⟨m,l,first,second⟩ := seq_iff.mp steps
  exact Assign.bind_some_iff.mpr ⟨_,row_image first,remaining_image second⟩

def canonical (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalChain.Program)
    (w : World S) (a : Calendars) : Option (Env × World S × Calendars) := do
  let (i,id,extra,u) := inputImage r ctx w
  let e ← bindings strict ctx i
  rowImages strict r ctx id extra e u a

theorem canonical_image (ok : Pass (run strict r ctx g true) w a t b) :
    canonical strict r ctx w a = some (g,t,b) := by
  obtain ⟨i,id,h,e,u,first,header,more,_⟩ := split_run.mp ok
  rw [canonical,(input_image first).1]
  exact Assign.bind_some_iff.mpr ⟨e,header_image header,rows_image more⟩

theorem rows_exact (strict : Bool) (a : Calendars) (live : Live r ctx.params w)
    (first : TemporalChain.Bag r ctx.params ctx.first id w)
    (other : Stored r ctx.params w ctx.other extra)
    (vars : Vars (names ctx.changes) e) (locs : e.locals = (scope ctx.params i).locals)
    (ok : TemporalChain.check ctx) :
    ∃ g t b, Pass (rows strict r ctx id extra e g) w a t b ∧
      Vars (names ctx.changes) g ∧ g.locals = (scope ctx.params i).locals ∧ Extension w a t b := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨f,u,l,one,active,same,kept⟩ := row_exact strict "year2000" i a live first vars locs left
  obtain ⟨g,t,b,two,post,endLoc,more⟩ := remaining_exact strict i l (live.keep kept.kept)
    (other.keep kept.kept) active (same.trans locs) right
  exact ⟨g,t,b,choose_iff.mpr ⟨f,seq_iff.mpr ⟨u,l,one,two⟩⟩,
    post,endLoc.trans (same.trans locs),kept.trans more⟩

theorem canonical_result (strict : Bool) (ok : TemporalChain.ready ctx)
    (live : Live r ctx.params w) (a : Calendars) :
    ∃ g t b, canonical strict r ctx w a = some (g,t,b) ∧
      Pass (run strict r ctx g true) w a t b ∧ Pass (run strict r ctx g) w a t b ∧
      Executed strict r ctx w a g t b := by
  obtain ⟨unique,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,id,h,u,_,first,defaultRun⟩ := input_exact live a
  have built := (input_iff.mp defaultRun).1
  obtain ⟨e,start,vars,locs⟩ := header_exact (ctx:=ctx) strict i unique
  obtain ⟨g,t,b,ran,post,locals,ext⟩ := rows_exact strict a (live.keep built.kept)
    built.first built.other vars locs valid
  have proof : Pass (run strict r ctx g true) w a t b :=
    split_run.mpr ⟨i,id,h,e,u,first,start,ran,post,locals,(TemporalDay.same built.kept a).trans ext⟩
  exact ⟨g,t,b,canonical_image proof,proof,accepted proof,execution_iff.mp (accepted proof)⟩

theorem computed_iff (ok : TemporalChain.ready ctx) (live : Live r ctx.params w) :
    canonical strict r ctx w a = some (g,t,b) ↔ Pass (run strict r ctx g true) w a t b := by
  refine ⟨fun image => ?_,canonical_image⟩
  obtain ⟨_,_,_,out,run,_⟩ := canonical_result strict ok live a
  cases Option.some.inj (image.symm.trans out)
  exact run

end JsProof.Test262.TemporalChainComposition
