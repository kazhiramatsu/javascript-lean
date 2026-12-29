import Test262IteratorShapeNewTarget
import Test262Globals
import Test262PrototypeGuards
import ObjectGlobalBinding

/-! ECMA-262 §§18, 19.3, 27.1.3. Retain the intrinsic and method
identities of IteratorShape. Install the name and length properties
at their ordinary descriptor attributes using the methods table. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorSurface
open Objects
open BoundInvocation (key)
open IteratorShape (Entry functionProto fromId)
open IteratorPlan (iterCtor iterProto)
open IteratorTrace (Memory Cell root)

def signature : Properties.Method := ⟨[],"Iterator","Iterator",0⟩

theorem standard (e : Entry) :
    Constructors.Binds (Properties.standard "Iterator")
      (e.description.owner ++ [e.name]) e.description := by
  apply Constructors.lookup_iff.mp
  cases e with
  | fromFn => rfl
  | prototype m => cases m <;> rfl

theorem constructor_signature : Properties.intrinsicArity "Iterator" = some 0 := rfl

def install (o : Object) (entry : Properties.Method) (i : ObjectId) :=
  let name := (Properties.Site.mk entry .name).descriptor i
  let count := (Properties.Site.mk entry .length).descriptor i
  (o.put Assign.lengthKey count).put (key "name") name

def fn (e : Entry) := install IteratorShape.ordinaryFunction e.description e.id
def ctor := install IteratorShape.constructorObject signature iterCtor
def globalId := fromId + 1
def globalNode : Object :=
  {prototype := some root,properties := [(key "Iterator",IteratorPlan.hidden iterCtor)]}

def intrinsic : Memory :=
  let beforeFrom := ((IteratorShape.initial.nodes.drop 13).take (fromId-13))
  {IteratorShape.initial with nodes :=
    IteratorShape.prototypeObject ::
      IteratorPlan.methods.map (fun m => fn (.prototype m)) ++
      [ctor] ++ beforeFrom ++ [fn .fromFn,globalNode]}

def inert : Calls Cell := fun _ _ _ h => (.typeError,h)
def Read (i : ObjectId) (k : Key) (v : Objects.Value) :=
  Get inert intrinsic i k (.object i) 1 (.normal v,intrinsic)

theorem roots :
    (∀ strict, (TopLevel.Goal.script strict).thisValue globalId = .object globalId) ∧
    Read globalId (key "Iterator") (.object iterCtor) ∧
    Read iterCtor (key "prototype") (.object iterProto) ∧
    Lineage.direct intrinsic iterCtor = some (.normal (.object functionProto),intrinsic) :=
  ⟨fun _ => rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

theorem method_link (e : Entry) :
    Read e.path (key e.name) (.object e.id) ∧
    intrinsic.node e.id = some (fn e) ∧
    IteratorShape.Prototype IteratorShape.initial e ∧
    ¬ Constructors.Constructible (.method e.description) := by
  refine ⟨get_iff.mpr ?_,?_,IteratorShape.all_methods e⟩
  all_goals cases e with
  | fromFn => rfl
  | prototype m => cases m <;> rfl

end JsProof.Test262.IteratorSurface
