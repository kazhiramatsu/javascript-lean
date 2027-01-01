import FlowTemporalYearSetup

/-!
Every iteration preserves the table, inherited methods, array search and
preexisting heap. An arbitrary prefix and suffix can share the exact
counter environment and world. The optional table is never rebuilt.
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

abbrev Slice (strict : Bool) (r : TemporalYear.Realm) (p : TemporalYear.Program)
    (ref : Option ObjectId) :=
  Flow.Counter.Segment (S := World S) strict (key "year") p.stop (Matches strict r p ref)

abbrev Complete (strict : Bool) (r : TemporalYear.Realm) (p : TemporalYear.Program)
    (ref : Option ObjectId) :=
  Flow.Counter.Closed (S := World S) strict (key "year") p.stop (Matches strict r p ref)

theorem loop_iff :
    (∃ n, Complete strict r p ref y n e w f t) ↔
      CountedLoop.Runs strict (key "year") p.stop (TemporalYear.Body strict r p ref) y e w f t :=
  Flow.Counter.definition_iff body_iff

theorem append {m : Nat} :
    Complete strict r p ref y (n+m) e w f t ↔
    ∃ d u, Slice strict r p ref y n e w d u ∧ Complete strict r p ref (y+n) m d u f t :=
  Flow.Counter.closed_append

theorem retained (run : Slice strict r p ref y n e w f t) : w.extendsHeap t :=
  run.preserves (rel := World.extendsHeap) World.unchanged World.append keeps

theorem invariant (live : Invariant r p ref w) (run : Slice strict r p ref y n e w f t) :
    Invariant r p ref t :=
  ⟨live.1.keep (retained run),live.2.keep (retained run)⟩

theorem boundary (run : Slice strict r p ref y n e w f t) (era : Bool)
    (o : Object) (call : Calls S) :
    Flow.Counter.Trace
      (Flow.Counter.fragment strict (key "year") p.stop (body strict r p ref era o call) y n)
      (e,w) () (f,t) :=
  Flow.Counter.Segment.project (op := Matches strict r p ref)
    (code := body strict r p ref era o call) (fun step => project era o call step) run

theorem determined {m : Nat} {d : Env}
    (one : Complete strict r p ref y n e w f t) (two : Complete strict r p ref y m e w d u) :
    n = m ∧ f = d ∧ t = u :=
  Flow.Counter.Closed.unique (op := Matches strict r p ref)
    (code := body strict r p ref false {} refuse)
    (fun step => project false {} refuse step) one two

def Realized (strict : Bool) (p : TemporalYear.Program) (r : TemporalYear.Realm)
    (w : World S) (o : Object) (n : Nat) (final : Env) (out : World S) : Prop :=
  ∃ ref start env first, Trace (prepareHeap r p) w ref start ∧
    Flow.Counter.Trace (cells strict p w.heap.nodes.length ref) ⟨o,[]⟩ () env ∧
    Flow.Counter.Trace (Flow.Counter.declare strict (key "year") p.start) env () first ∧
    Complete strict r p ref p.start n first start final out ∧
    CountedLoop.Finished env (key "year") strict p.stop final

theorem real_iff (live : Live r p w) : (∃ n env t, Realized strict p r w o n env t) ↔
    Executed strict p r w o := by
  constructor
  · rintro ⟨n,final,last,ref,start,env,first,heap,bind,decl,run,done⟩
    obtain ⟨more,table⟩ := prepared_heap heap
    have inv := invariant ⟨live.keep more,table⟩ run.1
    exact ⟨ref,start,env,first,final,last,heap_iff.mp heap,(cells_iff.mp bind).1,
      (cells_iff.mp bind).2,Flow.Counter.declare_iff.mp decl,
      loop_iff.mp ⟨n,run⟩,done,World.append more (retained run.1),inv⟩
  · rintro ⟨ref,start,env,first,final,last,alloc,same,fixed,decl,loop,done,_,_⟩
    obtain ⟨n,run⟩ := loop_iff.mpr loop
    exact ⟨n,final,last,ref,start,env,first,heap_iff.mpr alloc,
      cells_iff.mpr ⟨same,fixed⟩,Flow.Counter.declare_iff.mpr decl,run,done⟩

end JsProof.Test262.TemporalYearComposition
