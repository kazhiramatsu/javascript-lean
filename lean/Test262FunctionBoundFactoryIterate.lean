import Test262FunctionBoundFactoryRowsOnly

/-! A single live array iterator owns the source cursor. The next method uses the ES2025 counter position on each request. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBoundFactory
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ClassDefinition (Callable Constructible)
open Iteration
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def resume (h : Memory) : Outcome Session V :=
  match Indexed.resume25 layout ⟨h,h.extra.cursor⟩ with
  | none => unsupported h
  | some (id,w) => (.normal (.object id),
      {w.heap with extra:={w.heap.extra with cursor:=w.cursor}})

def dispatch : Calls Session := fun f self args h =>
  if f = 2 ∧ self = (.object 6) ∧ args = [] then openIterator h
  else if f = 3 ∧ h.extra.active.map Value.object = some self ∧ args = [] then resume h
  else unsupported h

def hooks : Assignment.Closing.Hooks Session where
  call := dispatch
  callable _ i := decide (i = 2 ∨ i = 3)

theorem advanced {h : Memory} {j w}
    (step : Indexed.Step (Indexed.plain layout) ⟨h,h.extra.cursor⟩ (j,w)) :
    resume h = (.normal (.object j),{w.heap with extra:={w.heap.extra with cursor:=w.cursor}}) := by
  rw [resume,Indexed.pure_editions,Indexed.step_iff.mpr step]

end JsProof.Test262.FunctionBoundFactory
