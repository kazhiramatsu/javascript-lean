import Test262IteratorMapped
import ObjectInvoke

/-! Symbol is a writable, non-enumerable, configurable global data
property. The fresh lexical binding in this profile cannot shadow it.
Both modes therefore perform the same successful [[Set]]. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorSymbolWrite
open Objects
open GeneratorMeta (key)
open IteratorTrace (Memory Cell arrayProto valuesFn)
open IteratorPlan (staticRead static_get hidden)
open IteratorMapped (Read)

def constructorId := IteratorMapped.initial.nodes.length
def globalId := constructorId + 1
def nameKey := key "Symbol"
def iteratorKey := key "iterator"
def symbolKey := Key.symbol Symbols.Constant.iterator.id
def symbolValue := Objects.Value.symbol Symbols.Constant.iterator.id

def symbolObject : Object :=
  {properties := [(iteratorKey,.data symbolValue false false false)]}

def globalObject (value : Objects.Value) : Object :=
  {properties := [(nameKey,.data value true false true)]}

def initial : Memory :=
  let (_,h) := IteratorMapped.initial.allocate symbolObject
  (h.allocate (globalObject (.object constructorId))).2

def updated := initial.setNode globalId (globalObject .undef)

theorem write (call : Calls Cell) :
    Objects.Set call initial globalId nameKey .undef (.object globalId) initial.nodes.length
      (.normal true,updated) := set_iff.mpr rfl

theorem global_read :
    Read initial globalId nameKey (.object constructorId) ∧ Read updated globalId nameKey .undef :=
  ⟨static_get rfl,static_get rfl⟩

theorem fails (ops : Invocation.Operations Cell) :
    Invocation.getV ops updated .undef iteratorKey = some (.typeError,updated) :=
  Invocation.getV_iff.mpr (.nullish (.inl rfl))

def intact (h : Memory) : Bool :=
  decide (staticRead h globalId nameKey = some .undef) &&
  decide (staticRead h constructorId iteratorKey = some symbolValue) &&
  decide (staticRead h arrayProto symbolKey = some (.object valuesFn))

def Intact (h : Memory) :=
  Read h globalId nameKey .undef ∧ Read h constructorId iteratorKey symbolValue ∧
    Read h arrayProto symbolKey (.object valuesFn)

theorem preserved {h} (ok : intact h = true) : Intact h := by
  obtain ⟨both,proto⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨name,ctor⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨static_get (of_decide_eq_true name),static_get (of_decide_eq_true ctor),
    static_get (of_decide_eq_true proto)⟩

theorem independent : Intact updated ∧
    Read initial constructorId iteratorKey symbolValue ∧ Read initial arrayProto symbolKey (.object valuesFn) :=
  ⟨preserved rfl,static_get rfl,static_get rfl⟩

end JsProof.Test262.IteratorSymbolWrite
