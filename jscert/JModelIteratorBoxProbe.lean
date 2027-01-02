import JModelIteratorBoxConvert

/-!
The installed accessor records the type of its receiver on each call. Each probe inspects that record before a later conversion can overwrite the observation.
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

def probeValue (wrapped : Bool) (test : Probe) : Code Memory V :=
  if wrapped then construct (.string test.value) else .done (.primitive (.text test.value))

theorem probe_value (wrapped : Bool) (test : Probe) (h : Memory) :
    effect (probeValue wrapped test) h = IteratorBox.probeValue h wrapped test := by
  cases wrapped with
  | false => rfl
  | true => exact construct_eq _ _

def probe (mode wrapped : Bool) (test : Probe) : Code Memory Unit :=
  (probeValue wrapped test).bind fun v => (convert mode v).bind fun _ =>
    .read fun u => insist (decide (localValue u "observedType" = some (.primitive test.expected))) (.done ())

theorem probe_eq (mode wrapped : Bool) (test : Probe) (h : Memory) :
    store (probe mode wrapped test) h = IteratorBox.probe mode h wrapped test := by
  rw [probe,store_bind,probe_value,IteratorBox.probe]
  apply continue_eq
  rintro ⟨v,t⟩
  rw [store_bind,convert_eq]
  apply continue_eq
  rintro ⟨i,u⟩
  rw [store_read,store_test]
  rfl

theorem observed {mode wrapped : Bool} {test : Probe} {h u : Memory}
    (ran : Ends (probe mode wrapped test) h () u) :
    ∃ v t i, Ends (probeValue wrapped test) h v t ∧ Ends (convert mode v) t i u ∧
      localValue u "observedType" = some (.primitive test.expected) := by
  obtain ⟨v,t,i,made,got,seen⟩ := IteratorBox.probed
    ((probe_eq _ _ _ _).symm.trans (store_iff.mp (relation.mp ran)))
  refine ⟨v,t,i,?_,?_,seen⟩
  · rw [relation,Flow.Linear.runs_iff,probe_value]
    exact made
  · rw [relation,Flow.Linear.runs_iff,convert_eq]
    exact got

def numberTest (mode : Bool) (test : NumberTest) : Code Memory Unit :=
  install.bind fun _ =>
    IteratorCollect.compare (actions mode none) numberProto (.primitive (.number test.value))
      (test.expected.map Objects.Value.primitive)

theorem number_eq (mode : Bool) (test : NumberTest) :
    store (numberTest mode test) initial = IteratorBox.prepare mode test := by
  rw [numberTest,store_then,install_eq,IteratorBox.prepare]
  apply continue_eq
  intro h
  exact IteratorCollect.compare_eq _ _ _ _ _

def fromScript (mode : Bool) (n : NumberTest) (x : Values.Number) (test : NumberTest)
    (s : Values.Text) (xs : List Values.Datum) (a b : Probe) : Code Memory Unit :=
  (numberTest mode n).bind fun _ =>
    (rejectNumber mode x).bind fun _ =>
      (construct (.numeric test.value)).bind fun v =>
        (collect mode v test.expected).bind fun _ =>
          (collect mode (.primitive (.text s)) xs).bind fun _ =>
            installGetter.bind fun _ =>
              (probe mode false a).bind fun _ => probe mode true b

theorem from_eq (mode : Bool) (n : NumberTest) (x : Values.Number) (test : NumberTest)
    (s : Values.Text) (xs : List Values.Datum) (a b : Probe) :
    store (fromScript mode n x test s xs a b) initial = IteratorBox.fromScript mode n x test s xs a b := by
  rw [fromScript,store_then,number_eq,IteratorBox.fromScript]
  apply continue_eq
  intro h
  rw [store_then,reject_eq]
  apply continue_eq
  intro t
  rw [store_bind,construct_eq]
  apply continue_eq
  rintro ⟨v,u⟩
  rw [store_then,collect_eq]
  apply continue_eq
  intro e
  rw [store_then,collect_eq]
  apply continue_eq
  intro f
  rw [store_then,getter_eq]
  apply continue_eq
  intro k
  rw [store_then,probe_eq]
  apply continue_eq
  intro l
  exact probe_eq _ _ _ _

end JsProof.JSCert.Registered.IteratorBoxing
