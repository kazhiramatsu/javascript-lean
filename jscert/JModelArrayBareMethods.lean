import JModelArrayBareGuard
import JModelArrayLocaleVM
import FlowClassConcatRun
import FlowClassSearchRun
import FlowClassSortRun

/-!
Compile entry to the complete family of borrowed Array methods. In
particular, a missing receiver stops flattening before the continuation
can examine the mapper, depth, species or array length. This is true
even if that continuation would fail to execute at the supplied budget.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.BareArray
open Objects Flow
open Flow.Linear (Code machine)
open Flow.Effect (Implements)
open Test262.GeneratorMeta (V)
variable {S A : Type} {h : Heap S} {m : IndexSearch.Methods S Empty Empty}
  {ops : ArraySearch.Ops S} {self : V} {fuel : Nat}

def Refuses (h : Heap S) (op : Code (Heap S) (Objects.Completion A)) :=
  VM.Trace Linear.expansion (VM.start op h) (VM.start (.done .typeError) h)

theorem untouched (m : IndexSearch.Methods S Empty Empty)
    (later : ObjectId → Code (Heap S) (Objects.Completion A)) :
    Refuses h (ObjectEffect.next (IndexSearch.boxed m .undef) later) :=
  VM.execution_iff.mpr .done

def iterator (m : IndexSearch.Methods S Empty Empty) (kind : Iteration.Indexed.Kind) (v : V) :
    Code (Heap S) (Objects.Completion (Iteration.Indexed.World S)) :=
  Coercion.transform (IndexSearch.boxed m v) fun out =>
    Outcome.map (fun i => Iteration.Indexed.start out.2 i kind) out

theorem iterator_iff (ok : IndexSearch.Models machine m ops) {k} :
    Refuses h (iterator m k self) ↔ ArrayBare.create ops k h self = some (.typeError,h) :=
  Implements.trace (ObjectEffect.map (IndexSearch.boxed_iff ok self)
    (fun out => Outcome.map (fun i => Iteration.Indexed.start out.2 i k) out))

def flat (ops : ArrayFlat.Ops S) (width fuel : Nat) (method : ArrayFlat.Method) (v : V) :
    Code (Heap S) (Objects.Completion V) :=
  ObjectEffect.next (IndexSearch.boxed (ArrayMethods.search ops.callback.base) v)
    fun i => ObjectEffect.lift (ArrayFlat.start ops width fuel method i)

theorem flat_iff {o : ArrayFlat.Ops S} {width} {method : ArrayFlat.Method} :
    Refuses h (flat o width fuel method self) ↔
      ArrayFlat.invoke o width fuel h ⟨method,self⟩ = some (.typeError,h) :=
  Implements.trace (ObjectEffect.chain (IndexSearch.boxed_iff (ArrayMethods.search_ok _) _)
    (fun i => ObjectEffect.atomic (ArrayFlat.start o width fuel method i)))

def concat (o : ArrayConcat.Ops S) : ConcatSchedule.Methods S Empty Empty where
  range := ArrayMethods.range o.range
  symbol := o.spreadSymbol
  isArray i := ObjectEffect.lift fun h => o.isArray h i

theorem concat_ok (o : ArrayConcat.Ops S) : ConcatSchedule.Models machine (concat o) o :=
  ⟨ArrayMethods.range_ok _,rfl,fun _ => ObjectEffect.atomic _⟩

def Searching (o : ArraySearch.Ops S) (h : Heap S) (r : ArraySearch.Request) (fuel : Nat) :=
  VM.Trace Linear.expansion (VM.start (IndexSearch.run (ArrayMethods.search o) o r fuel) h)
    (VM.start (.done ⟨.typeError,h,[]⟩) h)

theorem searching_iff {r : ArraySearch.Request} :
    Searching ops h r fuel ↔ ArraySearch.run ops h r fuel = some ⟨.typeError,h,[]⟩ := by
  rw [Searching,IndexSearch.visits (ArrayMethods.search_ok _),ArraySearch.run_iff]
  exact and_congr Iff.rfl (and_iff_left rfl)

end JsProof.JSCert.Registered.BareArray
