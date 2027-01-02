import FlowClassOrdinarySet
import FlowAnnexIterationPull
import FlowLinearOptional
import Test262EvalBuiltin

/-!
Use the real ordinary object algorithms for the binding declaration,
the assignment to that binding, and reading its stored value back.
The helper and the enumeration keep their own lexical name and value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalBuiltinComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Objects (Calls ObjectId Key Heap)
open Values (Text)
open GeneratorMeta (V Store num key ascii)
open EvalBuiltin (evalId lengthKey prototypeKey lengthDescriptor builtin world initial saved scopeHeap
  shortened Profile success trial)
variable {h t u : Store} {call : Calls Unit} {i : ObjectId} {k : Key}
  {v : V} {strict : Bool} {profile : Profile} {p : EvalBuiltin.Program}

abbrev Action := Code Store Unit

def read (call : Calls Unit) (i : ObjectId) (k : Key) (fuel : Nat) (expected : V) : Action :=
  (AnnexIteration.read call i k (.object i) fuel).bind fun got =>
    require (got = .normal expected) (.done ())

def write (call : Calls Unit) (i : ObjectId) (k : Key) (value : V) (ok : Bool) : Action :=
  (Flow.OrdinaryAccess.set (AnnexIteration.fire call) i k value (.object i) 1).bind fun got =>
    require (got = .normal ok) (.done ())

theorem checked {A : Type} [DecidableEq A] {x : Code Store A} {expected : A} :
    Trace (x.bind fun got => require (got = expected) (.done ())) h () t ↔
      Trace x h expected t := by
  rw [bind_iff]
  constructor
  · rintro ⟨got,mid,ran,yes⟩
    obtain ⟨rfl,last⟩ := require_iff.mp (Flow.VM.execution_iff.mp yes)
    cases (Flow.Runs.done_iff.mp last).2
    exact ran
  · exact fun ran => ⟨_,_,ran,Flow.VM.execution_iff.mpr (require_iff.mpr ⟨rfl,.done⟩)⟩

theorem read_iff {fuel} : Trace (read call i k fuel v) h () t ↔
    Objects.Get call h i k (.object i) fuel (.normal v,t) :=
  checked.trans AnnexIteration.read_iff

theorem write_iff {ok} : Trace (write call i k v ok) h () t ↔
    Objects.Set call h i k v (.object i) 1 (.normal ok,t) := by
  rw [write,checked,Trace,Flow.VM.execution_iff,
    Flow.OrdinaryAccess.set_iff (AnnexIteration.models call),Objects.set_iff]

def declare (name : String) : Action := .read fun h =>
  let (id,t) := h.allocate (EvalBuiltin.declaration name)
  require (h.node id = none ∧ id = 7) (.write t (.done ()))

def save (call : Calls Unit) (name : String) (v : V) : Action :=
  (write call 7 (key name) v true).bind fun _ => read call 7 (key name) 1 v

theorem created (name) : Trace (declare name) initial () (scopeHeap name) := by
  rw [Trace,trace_iff]; rfl

theorem stored (name v call) :
    Trace (save call name v) (scopeHeap name) () (saved name v) := by
  obtain ⟨_,set,get⟩ := EvalBuiltin.var_saved call name v
  exact then_iff.mpr ⟨_,write_iff.mpr set,read_iff.mpr get⟩

theorem store_iff {name} : Trace ((declare name).bind fun _ => save call name v) initial () t ↔
    EvalBuiltin.Saved name v call ∧ t = saved name v := by
  have ok := then_iff.mpr ⟨_,created name,stored name v call⟩
  exact ⟨fun run => ⟨EvalBuiltin.var_saved call name v,(unique run ok).2⟩,
    fun ⟨_,eq⟩ => eq.symm ▸ ok⟩

end JsProof.Test262.EvalBuiltinComposition
