import FlowTemporalYearLoop
import FlowCounterBounds

/-!
Combine heap initialization, lexical bindings, Script declaration and
the loop into one VM program. The final global environment and heap are
jointly determined. Checked inputs also fix the loop's exact length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalYearComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalWorld
open TemporalYear
open GeneratorMeta (key str V ascii)
open Flow (Runs)
open TopLevel (Env)
variable {S : Type} {sys : Machine S} {w t u : World S} {o : Object}
  {p : TemporalYear.Program} {r : TemporalYear.Realm} {strict era : Bool}
  {ref : Option ObjectId} {y i j n : Nat} {a b : CalendarYear.Answer}
  {e f : Env}

def program (strict : Bool) (r : TemporalYear.Realm) (p : TemporalYear.Program)
    (era : Bool) (call : Calls S) (n : Nat) : Flow.Counter.Code (Env × World S) Unit :=
  .read fun state =>
    (Flow.Counter.right (prepareHeap r p)).bind fun ref =>
      Flow.Counter.seq
        (Flow.Counter.left (cells strict p state.2.heap.nodes.length ref))
        (Flow.Counter.program strict (key "year") p.stop
          (body strict r p ref era state.1.target call) p.start n)

theorem trace_program (era : Bool) (call : Calls S)
    (h : Realized strict p r w o n e t) :
    Flow.Counter.Trace (program strict r p era call n) (⟨o,[]⟩,w) () (e,t) := by
  obtain ⟨ref,start,env,first,heap,bind,decl,run,_⟩ := h
  rw [program,Flow.Counter.trace_iff,Runs.read_iff,← Flow.Counter.trace_iff]
  refine Flow.Counter.bind_iff.mpr
    ⟨ref,(⟨o,[]⟩,start),Flow.Counter.right_iff.mpr ⟨rfl,heap⟩,?_⟩
  refine Flow.Counter.seq_iff.mpr
    ⟨(env,start),Flow.Counter.left_iff.mpr ⟨bind,rfl⟩,?_⟩
  exact Flow.Counter.project (code := body strict r p ref era o call)
    (op := Matches strict r p ref) (fun step => project era o call step) decl run

theorem unique_script {m : Nat} (left : Realized strict p r w o n e t)
    (right : Realized strict p r w o m f u) : n = m ∧ e = f ∧ t = u := by
  obtain ⟨ref,start,env,first,heap,bind,decl,run,_⟩ := left
  obtain ⟨_,_,_,_,heap',bind',decl',run',_⟩ := right
  obtain ⟨rfl,rfl⟩ := unique heap heap'
  cases (Flow.Counter.unique bind bind').2
  cases (Flow.Counter.unique decl decl').2
  exact determined run run'

theorem exact_size (ok : check p = true) (h : Realized strict p r w o n e t) :
    n = p.stop - p.start := by
  have bounds := (all_years.mp ok).1
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at bounds
  obtain ⟨_,_,_,_,_,_,_,run,_⟩ := h
  exact Flow.Counter.length run (Nat.le_of_lt bounds.2.2.1)
    (Nat.le_trans bounds.2.2.2.1 (by decide))

theorem checked_trace (ok : check p = true) (live : Live r p w)
    (fresh : o.own (key "year") = none) (openForWrite : o.extensible = true) (strict : Bool) :
    ∃ e t, Realized strict p r w o (p.stop - p.start) e t ∧
    ∀ era call, Flow.Counter.Trace (program strict r p era call (p.stop - p.start))
      (⟨o,[]⟩,w) () (e,t) := by
  obtain ⟨n,e,t,run⟩ := (real_iff live).mpr ((verified ok strict).execute _ _ _ _ live fresh openForWrite)
  cases exact_size ok run
  exact ⟨e,t,run,fun era call => trace_program era call run⟩

end JsProof.Test262.TemporalYearComposition
