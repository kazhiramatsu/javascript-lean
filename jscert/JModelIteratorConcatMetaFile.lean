import JModelIteratorConcatPrototype

/-!
Metadata helpers are selected by the parser’s flag. Both shape and descriptor profiles use the checked initial realm, with any intermediate diagnostic heaps confined to the probe.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatMetadata
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session concatId installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatMeta (entry initial inspected tagOps linked)
open IteratorInner.ValuesPath (beginAt actions)
open IteratorTrace (Cell valuesFn)
open IteratorFrom (ObjectResult func)
open IteratorInner (mapActions extend)
open GeneratorMeta (ascii key Probe)
open IteratorPlan (iterCtor)
open IteratorShape (functionProto)
open ConcatClient (begin begin_eq)

def scriptCode : IteratorConcatMeta.Program → Code Memory Unit
  | .metadata field q => metadata field q
  | .constructor => nonConstructor
  | .prototype => prototype
  | .typeOf d => typeOf d
  | .instanceOf r => instances r
  | .helpersOf x r y => helpers x r y

theorem code_eq (p : IteratorConcatMeta.Program) :
    store (scriptCode p) initial = p.run := by
  cases p with
  | metadata => exact metadata_eq _ _
  | constructor => exact constructor_eq
  | typeOf => exact type_eq _
  | prototype => exact prototype_eq
  | instanceOf => exact instances_eq _
  | helpersOf => exact helpers_eq _ _ _

def Completed (flag : Bool) (p : IteratorConcatMeta.Program) :=
  p.helper = flag ∧ ∃ z, Ends (scriptCode p) initial () z

variable {flag strict : Bool} {p : IteratorConcatMeta.Program}

theorem trace_iff {z : Memory} :
    Ends (scriptCode p) initial () z ↔ IteratorConcatMeta.Complete z p := by
  rw [relation,store_iff,code_eq,IteratorConcatMeta.run_iff]

theorem complete_iff : Completed flag p ↔ IteratorConcatMeta.Passed flag p :=
  and_congr Iff.rfl (exists_congr fun _ => trace_iff)

theorem accepted : p.accept flag = true ↔ Completed flag p :=
  IteratorConcatMeta.accept_iff.trans complete_iff.symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} :
    IteratorConcatMeta.Pass flag strict src ↔
    Accepted sys w IteratorConcatMeta.lexAll IteratorConcatMeta.parse strict src (Completed flag) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl complete_iff.symm)

end JsProof.JSCert.Registered.ConcatMetadata
