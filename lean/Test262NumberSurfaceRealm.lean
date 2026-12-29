import Test262NumberSurfaceConstants
import Test262PrototypeGuards
import Test262IntrinsicOwnMaterialize

/-! Number and the global object share the exact parseFloat and
parseInt functions. Number.prototype and the global Number binding
are distinct. Independent statements only observe their named keys. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.NumberSurface
open Objects
open PrototypeGlobals (key)
open DescriptorScripts (V)
open Assignments (ascii)

def number := 1
def functionProto := 2
def numberProto := 3
def math := 6
def global := 7

def Constant.holder : Constant → ObjectId
  | .sqrtHalf => math
  | _ => number

def Constant.key (k : Constant) : Key := PrototypeGlobals.key k.name
def Constant.desc (k : Constant) := Descriptor.data (.primitive (.number k.value)) false false false

def numberConstants : List Constant :=
  [.maximum,.minimum,.nan,.positive,.negative,.maxSafe,.minSafe,.epsilon]

def alias (id : ObjectId) := Descriptor.data (.object id) true false true

def aliases := [(key "parseFloat",alias 4),(key "parseInt",alias 5)]

def constructorNode : Object :=
  {prototype := some functionProto, properties :=
    [(key "length",BoundProperties.length 1),
     (key "prototype",.data (.object numberProto) false false false)] ++ aliases ++
    numberConstants.map fun k => (k.key,k.desc)}

def world : Heap Unit :=
  let intrinsic : Object := {prototype := some functionProto}
  let globalNode : Object := {prototype := some 0,properties :=
    [(key "Number",alias number),(key "Math",alias math),(Constant.nan.key,Constant.nan.desc)] ++ aliases}
  {nodes := [{},constructorNode,{prototype := some 0},{prototype := some 0},intrinsic,intrinsic,
    {prototype := some 0,properties := [(Constant.sqrtHalf.key,Constant.sqrtHalf.desc)]},
    globalNode],extra := ()}

theorem lineage (r : Boxing.Realm Unit) :
    Lineage.isPrototypeOf r world (.object functionProto) (.object number) =
      some (.normal true,world) := (Lineage.object_test r rfl).1

theorem present (k : Constant) :
    ∃ o, world.node k.holder = some o ∧ o.own k.key = some k.desc := by
  cases k <;> exact ⟨_,rfl,rfl⟩

def Inspected (k : Constant) : Prop :=
  (∀ call, Constants.FrozenProbe call world k.holder k.key
    (.primitive (.number k.value)) (.primitive (.number k.trial))) ∧
  PrototypeGuards.Refuses world k.holder k.key

theorem inspected (k : Constant) : Inspected k := by
  obtain ⟨o,node,own⟩ := present k
  refine ⟨fun call => Constants.frozen_probe call node own ?_,
    PrototypeGuards.refuses (v := .primitive (.number k.value)) ⟨o,node,own⟩⟩
  intro eq
  exact different k (Values.Datum.number.inj (Objects.Value.primitive.inj eq))

theorem readable (k : Constant) :
    IntrinsicOwn.Reads world k.holder k.key (.primitive (.number k.value)) :=
  fun call => ((inspected k).1 call).1

theorem explicit_trial (k : Constant) (v : Values.Number) (ne : k.value ≠ v) :
    ∀ call, Properties.WriteProbe call world k.holder k.key (.primitive (.number k.value))
      (.primitive (.number v)) false world := by
  obtain ⟨o,node,own⟩ := present k
  intro call
  apply PrototypeGuards.read_only ⟨o,node,own⟩
  exact fun eq => ne (Values.Datum.number.inj (Objects.Value.primitive.inj eq))

end JsProof.Test262.NumberSurface
