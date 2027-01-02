import FlowDataViewEvents
import FlowTypedArrayMember
import FlowClassLinearClosed
import FlowClassLinearFallback
import FlowClassOrdinarySet
import FlowClassDescriptorDefine
import FlowDescriptorsProbe
import Test262TypedDefine

/-! Execute ordinary property operations inside the heap component
of the descriptor-test frame. Reflect.defineProperty reads the fresh
attribute object and checks its fields in specification order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineComposition
open TypedDefine
open Objects (Heap ObjectId Object Key)
open GeneratorMeta (V flag key num)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code effect store fetch require insist machine)
open DataViewFlow (Trace)
variable {p : TypedDefine.Program} {a : EnvironmentView} {h t : Frame}
  {family : Family} {s : Style} {q : Key} {e : Element} {f : Factory}
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (Cell closed closed_iff effect_of_implements)

def contents : Cell Frame Memory where
  get := Frame.heap
  put s m := {s with heap := m}
  readBack := fun _ _ => rfl
  untouched := fun _ => rfl
  overwrite := fun _ _ _ => rfl

def reflect (k : Key) (attr : Attr) (big : Bool) : Code Memory (Objects.Completion V) :=
  .read fun m =>
    .write (m.setNode 4 (attr.object big)) <|
      Flow.DescriptorEffect.define .reflect hooks (dispatch hooks.call) 2 receiver k (.object 4)

theorem reflect_effect (k : Key) (attr : Attr) (big : Bool) (m : Memory) :
    effect (reflect k attr big) m = reflected m k attr big := by
  rw [reflect,effect,effect,reflected]
  exact effect_of_implements (Flow.DescriptorEffect.define_iff
    (hooks:=hooks) (dispatches hooks.call) .reflect 2 receiver k (.object 4)) _

def write (k : Key) :=
  Flow.OrdinaryAccess.set (dispatch DescriptorScripts.invoke) 1 k (flag true) receiver 3

theorem write_effect (k : Key) (m : Memory) :
    effect (write k) m = Objects.set DescriptorScripts.invoke m 1 k (flag true) receiver 3 :=
  effect_of_implements
    (Flow.OrdinaryAccess.set_iff (dispatches DescriptorScripts.invoke) 1 k (flag true) receiver 3) m

def read (k : Key) :=
  TypedIntrinsic.read DescriptorScripts.invoke 1 k 3

theorem read_effect (k : Key) (m : Memory) :
    effect (read k) m = Objects.get DescriptorScripts.invoke m 1 k receiver 3 :=
  effect_of_implements (Flow.OrdinaryAccess.get_iff
    (dispatches DescriptorScripts.invoke) 1 k receiver 3) m

def probe (k : Key) (op : DescriptorScripts.Probe) :=
  closed (Descriptors.probe op receiver (EnvValue k) .undef none)

theorem probe_effect (k : Key) (op : DescriptorScripts.Probe) (m : Memory) :
    effect (probe k op) m =
      (DescriptorScripts.inspectProbe op m receiver (EnvValue k) .undef none).map (Prod.mk ()) :=
  Flow.Linear.saved_eq m fun _ =>
    (closed_iff (sys:=Flow.plain Empty.elim)).trans Descriptors.probe_iff

end JsProof.Test262.TypedDefineComposition
