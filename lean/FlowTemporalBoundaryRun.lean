import FlowTemporalBoundaryKeep

/-!
One program covers setup and both loops. Input objects, tables and
slots need no postcondition oracle. Their preservation follows even
when either input list is empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBoundary (Live Execution)
open TemporalBoundary.Dense (Methods)

structure Names where
  amounts : List (Entry Amount)
  dates : List (Entry Start)
  durationsId : ObjectId
  datesId : ObjectId
  env : Env

def run (strict : Bool) (r : Host) (pr : TemporalBoundary.Program) (g : Env) : Plan S :=
  capture fun w _ =>
    choose fun q : Names =>
      seq (input strict r pr q.amounts q.dates w.heap.nodes.length q.durationsId q.datesId q.env)
        (nested strict r pr q.durationsId q.datesId q.amounts q.dates q.env g)

theorem execution_iff (live : Live r pr.params w) (methods : Methods r w) :
    Pass (run strict r pr g) w a t b ↔ Execution strict r pr w a g t b := by
  rw [run,capture_iff,choose_iff]
  constructor
  · rintro ⟨⟨ds,xs,i,j,e⟩,steps⟩
    obtain ⟨u,l,first,last⟩ := seq_iff.mp steps
    have init := (input_iff live methods).mp first
    have done := nested_keeps init.scope.vars last
    exact ⟨⟨ds,xs,_,i,j,e,u,l,init,nested_iff.mp last,done,init.tables.keep done.kept,
      init.optionAt.keep done.kept.kept⟩,init.kept.trans done.kept⟩
  · intro exec
    obtain ⟨ds,xs,opt,i,j,e,u,l,first,last,_⟩ := exec.trace
    obtain rfl := first.option
    exact ⟨⟨ds,xs,i,j,e⟩,seq_iff.mpr
      ⟨u,l,(input_iff live methods).mpr first,nested_iff.mpr last⟩⟩

theorem frame (live : Live r pr.params w) (methods : Methods r w)
    (ran : Pass (run strict r pr g) w a t b) : Extension w a t b :=
  ((execution_iff live methods).mp ran).kept

theorem realize (strict : Bool) (live : Live r pr.params w) (methods : Methods r w)
    (a : Calendars) (ok : TemporalBoundary.Checked pr) :
    ∃ g t b, Pass (run strict r pr g) w a t b := by
  obtain ⟨g,t,b,exec⟩ := TemporalBoundary.execution strict live methods a ok
  exact ⟨g,t,b,(execution_iff live methods).mpr exec⟩

end JsProof.Test262.TemporalBoundaryComposition
