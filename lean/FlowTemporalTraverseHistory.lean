import FlowTemporalWrapPlain

/-!
Matrix and pair programs reserve a final lexical name during
declaration instantiation. Declarations preceding the table keep
that cell in its temporal dead zone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTraversal
open Objects Objects.Temporal
open GeneratorMeta (V)
open TemporalMerge (Calendars)
open TemporalDistance (Host)
open TemporalDay (Extension same)
open TemporalMatrixComposition (loop walk walk_step)
open TemporalBoundary.Dense (Table result)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i : ObjectId} {r : Host} {k : Nat} {all xs : List α} {cell : α → V}

open TemporalMove (Context Store Statement Scope)
open TemporalDistanceComposition (plain_exact)
open TemporalWrapComposition (concrete projected)
open TemporalMatrix (scope tableName)
open TemporalMatrixComposition (setup)
open TopLevel (Env)
variable {ds : List Statement} {st last : Store} {c : Context} {e : Env}
  {strict : Bool} {target : Object}

def declareImage (strict : Bool) (target : Object) (ds : List Statement) : Option Env :=
  TemporalDistanceComposition.initial strict (ds.map TemporalDistance.Action.plain) target

theorem declared_iff :
    declareImage strict target ds = some e ↔ TemporalMove.Prepared strict ds target e := by
  rw [declareImage,TemporalDistanceComposition.initial_iff,projected]

theorem history (strict : Bool) (ok : ds.all TemporalMatrix.allowed)
    (ready : TemporalMove.State r.prior c st e w a) (sc : Scope st e (scope ds))
    (trace : TemporalMove.run c st ds = some last) :
    ∃ f t b, concrete r c st e w a ds = some (f,t,b) ∧ Pass (setup strict r c e ds f) w a t b ∧
      Extension w a t b ∧ TemporalMove.State r.prior c last f t b ∧ TemporalDay.Pending f [tableName] := by
  induction ds generalizing st e w a with
  | nil =>
    cases trace
    exact ⟨e,w,a,rfl,check_iff.mpr ⟨rfl,rfl,rfl⟩,same (World.unchanged _) _,ready,sc.1⟩
  | cons s ds ih =>
    rw [TemporalMove.run] at trace
    obtain ⟨mid,one,tail⟩ := Civil.Shift.unpack trace
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    have sc' : Scope st e (s :: TemporalDistance.outer ((scope ds).map TemporalDistance.Action.plain)) :=
      by rw [projected]; exact sc
    obtain ⟨g,u,l,image,ran,ex,more,post⟩ := plain_exact strict first ready sc' one
    rw [projected] at more
    obtain ⟨f,t,b,result,steps,keep,final,pending⟩ := ih rest post more tail
    refine ⟨f,t,b,?_,choose_iff.mpr ⟨g,seq_iff.mpr ⟨u,l,ran,steps⟩⟩,ex.trans keep,final,pending⟩
    rw [concrete]
    exact Assign.bind_some_iff.mpr ⟨_,one,Assign.bind_some_iff.mpr ⟨_,image,result⟩⟩

end JsProof.Test262.TemporalTraversal
