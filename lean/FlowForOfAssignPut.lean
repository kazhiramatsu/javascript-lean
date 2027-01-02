import FlowClassOrdinarySet
import FlowAnnexIterationPull
import FlowForOfScopeFrames
import FlowForOfGenerator
import Test262ForOfAssignData

/-!
An outer binding and a property reference have different effects.
The field plan dispatches Set with the real receiver, then reads back
the property from the changed heap. The named case writes the outer
cell before loading through the global environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfAssignComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ForOf (Scalar Exit Final ReturnResult)
open ForOf.Target (Atom Field receiver reason accessor calls world key Single)
open ForOfComposition (Execution Models Actions Closing Implements)
abbrev World := ForOf.Target.State
abbrev Lhs := ForOf.Target.Target
variable {s t : World} {x : Scalar} {lhs : Lhs} {b : Bool} {v : Atom}

def put (k : Field) (x : Atom) :=
  Flow.OrdinaryAccess.set (AnnexIteration.fire calls) 0 k x receiver 2

theorem put_iff {h q : Objects.Heap World} {result : Objects.Completion Bool}
    {k : Field} :
    Trace (put k v) h result q ↔ Objects.Set calls h 0 k v receiver 2 (result,q) :=
  Flow.VM.execution_iff.trans ((Flow.OrdinaryAccess.set_iff
    (AnnexIteration.models calls) ..).trans Objects.set_iff.symm)

def field (k : Field) (x : Atom) : Code (Objects.Heap World) Atom :=
  (put k x).bind fun
    | .normal true => (AnnexIteration.read calls 0 k receiver 2).bind fun
      | .normal v => .done v
      | _ => .blocked "field read failed"
    | _ => .blocked "field not assigned"

theorem field_trace (old : Option Atom) (k : Field) (v : Atom) :
    ∃ h, Trace (field k v) (world (ForOf.Target.start old k) {}) v h ∧
      h.extra = {} ∧ Trace (AnnexIteration.read calls 0 k receiver 2) h (.normal v) h := by
  obtain ⟨h,wrote,unchanged,read⟩ := ForOf.Target.update old k v
  exact ⟨h,bind_iff.mpr ⟨.normal true,h,put_iff.mpr wrote,bind_iff.mpr
    ⟨.normal v,h,AnnexIteration.read_iff.mpr read,done_iff.mpr ⟨rfl,rfl⟩⟩⟩,
    unchanged,AnnexIteration.read_iff.mpr read⟩

def name (x : Atom) : Code ForOf.Lexical.Memory Atom :=
  (ForOfScopeComposition.write x).bind fun _ =>
    (LexicalMemory.load ForOf.Lexical.globals).bind fun
    | .normal v => .done v
    | _ => .blocked "name not readable"

def assign (lhs : Lhs) (x : Atom) : Query.Op Atom :=
  match lhs with
  | .name =>
    (isolate {outside := .initialized .undef} (name x)).bind fun r => .done r.1
  | .field old k =>
    (isolate (world (ForOf.Target.start old k) {}) (field k x)).bind fun r => .done r.1

theorem assigned (lhs : Lhs) (x : Atom) : Query.eval (assign lhs x) = some x := by
  cases lhs with
  | name => rfl
  | field old k =>
    obtain ⟨_,wrote,_⟩ := field_trace old k x
    rw [assign,Query.bind,Query.run,trace_iff.mp wrote];rfl

theorem assign_iff {y : Atom} :
    Trace (assign lhs v) () y () ↔ ForOf.Target.assign lhs v = some y := by
  rw [Trace,Query.trace,assigned,ForOf.Target.assigned]

end JsProof.Test262.ForOfAssignComposition
