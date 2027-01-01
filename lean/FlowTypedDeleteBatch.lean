import FlowTypedDeleteSetup
import FlowIndependent
import FlowTypedCallbackInit
import Test262TypedArrayDeleteRun

/-! Each key visit starts on the same heap with a fresh receiver. The
postcondition checks the common prototype, detach flag and empty trap
log. The typed-array profile retains its dense forEach derivation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayDeleteComposition
open TypedArrayDelete
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {a : Snapshot} {h t : Store} {strict : Bool} {arg : Text}
variable {p : TypedArrayDelete.Program} {f : Factory} {k : Element} {le : Bool}
  {mem : Objects.DataViews.Bytes} {keys : Option (List Text)}

def Swept (p : TypedArrayDelete.Program) (a : Snapshot) (h : Store) (strict : Bool)
    (keys : Option (List Text)) :=
  (∀ ks, keys = some ks → ks.length ≤ Objects.ArraySearch.limit) ∧
  Flow.Independent.Trace expansion h
    (fun arg => Flow.Series.compile (command a strict arg) p.body)
    (fun _ _ t => t.node 2 = h.node 2 ∧ t.extra.detached = p.detach ∧ t.extra.trace = [])
    (keys.getD [[]])

theorem swept_iff (ready : TypedArrayIndex.Prepared p.sample k f le mem) :
    Swept p (p.sample.snapshot k f le mem) h strict keys ↔
    TypedArrayDelete.Swept p (p.sample.snapshot k f le mem) h strict keys := by
  rw [Swept,Flow.Independent.trace_iff]
  constructor
  · rintro ⟨bound,each⟩
    have one : ∀ arg ∈ keys.getD [[]],
        Visit p (p.sample.snapshot k f le mem) h strict arg := by
      intro arg hit
      obtain ⟨⟨⟩,u,steps,tail⟩ := each arg hit
      exact ⟨u,trace_iff.mp steps,tail⟩
    apply (TypedArrayDelete.swept_iff ready).mp
    cases keys with
    | none => exact (visit_iff ready).mpr (one [] (.head _))
    | some ks =>
      rw [batch,Bool.and_eq_true,decide_eq_true_iff,Values.checked_all]
      exact ⟨bound _ rfl,fun x hit => (visit_iff ready).mpr (one x hit)⟩
  · intro done
    have all : (∀ ks, keys = some ks → ks.length ≤ Objects.ArraySearch.limit) ∧
        ∀ arg ∈ keys.getD [[]], Visit p (p.sample.snapshot k f le mem) h strict arg := by
      cases done with
      | one run =>
        refine ⟨fun _ no => (by cases no),fun arg seen => ?_⟩
        have eq : arg = [] := List.mem_singleton.mp seen
        exact eq.symm ▸ run
      | loop bound each _ => exact ⟨fun _ eq => Option.some.inj eq ▸ bound,each⟩
    refine ⟨all.1,fun arg hit => ?_⟩
    obtain ⟨t,steps,tail⟩ := all.2 arg hit
    exact ⟨(),t,trace_iff.mpr steps,tail⟩

def Iteration (p : TypedArrayDelete.Program) (h : Store) (strict le : Bool) (f : Factory)
    (k : Element) :=
  ∃ mem, TypedFill.Initialized p.sample k (p.factories.effective f) le mem ∧
    Swept p (p.sample.snapshot k (p.factories.effective f) le mem) h strict p.keys

theorem iteration_iff : Iteration p h strict le f k ↔ TypedArrayDelete.Iteration p h strict le f k :=
  ⟨fun ⟨mem,init,done⟩ =>
      let ready := TypedFill.initialized_iff.mp init
      ⟨mem,ready,(swept_iff ready).mp done⟩,
    fun ⟨mem,ready,done⟩ => ⟨mem,TypedFill.initialized_iff.mpr ready,(swept_iff ready).mpr done⟩⟩

end JsProof.Test262.TypedArrayDeleteComposition
