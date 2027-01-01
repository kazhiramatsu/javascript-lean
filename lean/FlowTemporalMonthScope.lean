import FlowTemporalMonthOuter

/-!
As in the profile's script projection, the immutable bindings for the
row fixtures are observable only after construction. Bind actual heap
addresses from the VM, and show that the profile's offset formulas are
forced by the preceding allocation sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}
open Iteration (Indexed.Cursor)
open Objects.Iteration Objects.Assignment


open TemporalYear (bind)
def scope (p : TemporalMonth.Program) (id : Nat) (data : Tables) (o : Object) : Option Env :=
  let shared := bind (bind ⟨o,[]⟩ "calendar" (str p.calendar.name)) "options" (.object id)
  let nums := bind (bind shared "leapYear" (indexValue p.a.year)) "commonYear" (indexValue p.b.year)
  match p.source with
  | .entries => some (bind shared "sampleYears" (.object data.base))
  | .computed => do
    let x ← data.first
    let y ← data.second
    let a := bind nums "leapYearDaysInMonth" (.object x)
    let b := bind a "commonYearDaysInMonth" (.object y)
    return bind b "daysInMonth" (.object data.base)
  | .condition .. => some nums

theorem computed_scope (ok : Bounds p) (src : p.source = .computed)
    (step : Trace (computed r p call) (w.push (options r) none) tables t) (o : Object) :
    scope p w.heap.nodes.length tables o = some (reserved p o w.heap.nodes.length) := by
  obtain ⟨a,u,left,next⟩ := bind_iff.mp step
  obtain ⟨rfl,rfl⟩ := TemporalWorld.unique left (add_run _ r ok.2.2.1.1)
  obtain ⟨b,v,right,next⟩ := bind_iff.mp next
  obtain ⟨rfl,rfl⟩ := TemporalWorld.unique right (add_run _ r ok.2.2.2.1)
  obtain ⟨tab,z,new,rest⟩ := bind_iff.mp next
  obtain ⟨rfl,rfl⟩ := TemporalWorld.allocate_iff.mp (trace_iff.mp new)
  obtain ⟨_,_,tail⟩ := seq_iff.mp (trace_iff.mp rest)
  obtain ⟨_,_,tail⟩ := seq_iff.mp tail
  obtain ⟨_,_,_,done⟩ := Flow.Runs.bind_iff.mp tail
  cases done
  rw [TemporalMonth.count,TemporalMonth.count,TemporalMonth.count,scope,reserved,src]
  rfl

theorem scope_created (ok : Bounds p)
    (step : Trace (setup r p call) (w.push (options r) none) tables t) (o : Object) :
    scope p w.heap.nodes.length tables o = some (reserved p o w.heap.nodes.length) := by
  unfold setup at step
  cases src : p.source <;> rw [src] at step
  · obtain ⟨data,u,lit,rest⟩ := bind_iff.mp step
    obtain ⟨rfl,rfl⟩ := TemporalWorld.unique lit (literal_run r ok _)
    obtain ⟨_,_,_,done⟩ := bind_iff.mp rest
    cases trace_iff.mp done
    rw [scope,reserved,src]
    simp only [TemporalMonth.count]
  · exact computed_scope ok src step o
  · rw [scope,reserved,src]

end JsProof.Test262.TemporalMonthComposition
