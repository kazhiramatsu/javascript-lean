import JModelIteratorBoxFlat

/-!
One strictness parameter controls receiver binding for every step of a Script. A source declaration unused by the from branch never instantiates a generator there.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBoxing
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorBox.Driver (Actions driver)
open IteratorTrace (Cell Memory data)
open IteratorStream (iteratorKey)
open GeneratorMeta (V)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorBox (Literal initial Probe NumberTest actions numberProto numberEntries)
open IteratorBox.Driver (core context)
open IteratorFrom (cfg stringFn stringProto func)
open IteratorStream (Source)
open IteratorTrace (localValue setLocal)
open GeneratorMeta (key)

def scriptCode (mode : Bool) : IteratorBox.Program → Code Memory Unit
  | .flat g n x y xs => flatten mode g n x y xs
  | .from _ n x test s xs a b => fromScript mode n x test s xs a b

theorem code_eq (mode : Bool) (p : IteratorBox.Program) :
    store (scriptCode mode p) initial = p.run mode := by
  cases p with
  | flat => exact flatten_eq _ _ _ _ _ _
  | «from» => exact from_eq _ _ _ _ _ _ _ _

def Complete (mode : Bool) (p : IteratorBox.Program) := ∃ z, Ends (scriptCode mode p) initial () z

theorem completed_iff {mode : Bool} {p : IteratorBox.Program} {z : Memory} :
    Ends (scriptCode mode p) initial () z ↔ IteratorBox.Passed mode z p := by
  rw [relation,store_iff,code_eq,IteratorBox.run_iff]

theorem accepted {mode : Bool} {p : IteratorBox.Program} : p.check mode = true ↔ Complete mode p := by
  rw [IteratorBox.check_iff]
  exact exists_congr fun _ => completed_iff.symm

theorem modes {p : IteratorBox.Program} : p.both = true ↔ ∀ strict, Complete strict p := by
  rw [IteratorBox.both_iff]
  exact forall_congr' fun _ => exists_congr fun _ => completed_iff.symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorBox.Pass strict src ↔
    Accepted sys w IteratorBox.lexAll IteratorBox.parse strict src (Complete strict) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,z,lex,read,ran⟩
    exact ⟨ts,p,lex,read,z,completed_iff.mpr ran⟩
  · rintro ⟨ts,p,lex,read,z,ran⟩
    exact ⟨ts,p,z,lex,read,completed_iff.mp ran⟩

end JsProof.JSCert.Registered.IteratorBoxing
