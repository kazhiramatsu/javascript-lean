import JModelIteratorAdapterInspect
import JModelIteratorFromHandle

/-!
Resolve Iterator.from and its prototype before conversion. The ordinary property reads are recorded separately from the subsequent protocol run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorAdapters
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorAdapt (ClassSpec Source Bad Contrast Test)
open IteratorPlan (iterProto iterCtor hidden)
open IteratorShape (fromId ordinaryFunction functionProto)
open IteratorStream (iteratorKey listProto)
open Iteration.From (Handle)
open IteratorFrom (initial cfg)
open IteratorObserved (Field)
variable {fixed yes derived : Bool} {spec : ClassSpec} {src : Source} {mark : Test}
  {j c : ObjectId} {v : V} {w : Handle} {exit : Objects.Completion Handle} {q : Contrast}
open IteratorObserved (data_iff property_iff)
open GeneratorMeta (guarded)

def Convert (fixed : Bool) (ops : Hooks Cell) (h : Memory) (v : V)
    (exit : Objects.Completion Handle) (t : Memory) :=
  Field fixed ops.call h iterCtor (key "from") (.object fromId) ∧
  Field fixed ops.call h iterCtor (key "prototype") (.object iterProto) ∧
  Ends (IteratorConversion.run ops cfg v) h exit t ∧ (data t).invalid = false

theorem convert_iff :
    Convert false ops h v exit t ↔ IteratorAdapt.Converted ops h v (exit,t) :=
  and_congr property_iff (and_congr property_iff (and_congr IteratorConversion.run_iff Iff.rfl))

theorem convert_checked :
    Convert true ops h v exit t ↔ IteratorAdapt.convert ops h v = some (exit,t) := by
  constructor
  · rintro ⟨first,second,ran,clean⟩
    rw [relation,Flow.Linear.runs_iff,IteratorConversion.run_eq] at ran
    rw [IteratorAdapt.convert,data_iff.mp first,data_iff.mp second,ran]
    change (guard ((!(data t).invalid) = true) >>= fun _ : Unit => some (exit,t)) = _
    rw [clean]
    rfl
  · intro ok
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,second,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨out,ran,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨data_iff.mpr (of_decide_eq_true (guarded first)),
      data_iff.mpr (of_decide_eq_true (guarded second)),
      Flow.Linear.trace_iff.mpr ((IteratorConversion.run_eq _ _ _ _).trans ran),
      IteratorTrace.false_of_guard valid⟩

theorem project (ok : Convert true ops h v exit t) : Convert false ops h v exit t :=
  ⟨IteratorObserved.weaken ok.1,IteratorObserved.weaken ok.2.1,ok.2.2⟩

theorem success (ok : Convert fixed ops h v (.normal w) t) :
    ∃ mid record, Ends (IteratorConversion.obtainRecord ops cfg v) h (.normal record) mid ∧
      Ends (IteratorConversion.expose cfg record) mid (.normal w) t :=
  IteratorConversion.successful.mp ok.2.2.1

end JsProof.JSCert.Registered.IteratorAdapters
