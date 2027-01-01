import FlowTypedArrayVisits

/-!
The helper calls the constructor loop once for each selected factory.
Each row records both the factory and all visited constructors. The
inner callback may use a distinct plan for every pair of arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayVisits
open Flow.Linear Objects.TypedArrays TypedArrayFamily
open DataViewFlow (Trace)
variable {A B : Type} {xs ys zs : List A} {f : A → Code Unit Unit}
  {cb : Element → Code Unit Unit} {kinds log : List Element} {fs : List Factory}


abbrev Report := List (Factory × List Element)

variable {step : Factory → Element → Code Unit Unit}
  {good : Factory → Element → Prop} {result : Report}

def row (step : Factory → Element → Code Unit Unit) (kinds : List Element)
    (factory : Factory) : Code Unit (Factory × List Element) :=
  (visit (step factory) kinds).bind fun seen => .done (factory,seen)

def table (step : Factory → Element → Code Unit Unit) (kinds : List Element) :=
  Flow.Events.compile (row step kinds)

def expected (kinds : List Element) (fs : List Factory) : Report :=
  fs.map fun f => (f,kinds)

theorem row_iff {f : Factory} {out : Factory × List Element}
    (one : ∀ f e, Trace (step f e) () () () ↔ good f e) :
    Flow.Runs machine (row step kinds f) () out () ↔
      out = (f,kinds) ∧ Visits (good f) kinds := by
  rw [row,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨log,⟨⟩,run,last⟩
    cases last
    obtain ⟨rfl,seen⟩ := (visits (one f)).mp (Flow.VM.execution_iff.mpr run)
    exact ⟨rfl,seen⟩
  · rintro ⟨rfl,seen⟩
    exact ⟨_,(),Flow.VM.execution_iff.mp ((visits (one f)).mpr ⟨rfl,seen⟩),.done⟩

theorem table_iff (one : ∀ f e, Trace (step f e) () () () ↔ good f e) :
    Trace (table step kinds fs) () result () ↔
      result = expected kinds fs ∧ ∀ f ∈ fs, Visits (good f) kinds := by
  rw [Trace,Flow.VM.execution_iff,table]
  induction fs generalizing result with
  | nil =>
    constructor
    · intro r; cases r; exact ⟨rfl,fun _ h => nomatch h⟩
    · rintro ⟨rfl,_⟩; exact .done
  | cons f fs ih =>
    rw [Flow.Events.cons]
    constructor
    · rintro ⟨ev,⟨⟩,tail,first,rest,rfl⟩
      obtain ⟨rfl,seen⟩ := (row_iff one).mp first
      obtain ⟨rfl,more⟩ := ih.mp rest
      refine ⟨rfl,?_⟩
      intro g inside
      cases inside with
      | head => exact seen
      | tail _ mem => exact more _ mem
    · rintro ⟨rfl,all⟩
      exact ⟨(f,kinds),(),expected kinds fs,(row_iff one).mpr ⟨rfl,all f (.head _)⟩,
        ih.mpr ⟨rfl,fun g mem => all g (.tail f mem)⟩,rfl⟩

theorem append {gs : List Factory} :
    Trace (table step kinds (fs ++ gs)) () result () ↔
      ∃ left right, Trace (table step kinds fs) () left () ∧
        Trace (table step kinds gs) () right () ∧ result = left ++ right := by
  rw [Trace,table,Flow.Events.trace_append]
  exact ⟨fun ⟨l,⟨⟩,r,a,b,c⟩ => ⟨l,r,a,b,c⟩,fun ⟨l,r,a,b,c⟩ => ⟨l,(),r,a,b,c⟩⟩

end JsProof.Test262.TypedArrayVisits
