import Test262IntlIterableSyntax
import Test262IntlConstructionFacts
import Test262Reflexivity

/-!
The method and receiver projection has its own addresses, independent
of the iterator projection. The brand check must enter the continuation
before any lookup on the argument. Unbranded values cannot reach it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIterable
open Values Objects


open IntlConstruction (proto initial functionProto classPrototype access bound selected instanceOf Proper proper)
open GeneratorMeta (fn key Store)
open ConstructorRealm (instanceObject)

namespace Access

def metadata (m : Method) : Properties.Method :=
  ⟨["Intl","ListFormat","prototype"],m.name,m.name,1⟩
def fnId := 11
def owner (m : Method) :=
  (classPrototype .list).put (key m.name) (.data (.object fnId) true false true)
def before (m : Method) :=
  (((initial .list).setNode proto (owner m)).allocate (fn functionProto m.name 1)).2
def ready (m : Method) := ((before m).allocate (instanceObject proto)).2

def slots := Intl.register (fun _ _ => false) 12 .list
def enter {A : Type} (self : Objects.Value) (args : List Objects.Value) (m : Method)
    (k : ObjectId → List Objects.Value → Store → Option (Outcome Unit A)) :=
  Intl.enter slots "ListFormat" self args (ready m) k

structure Receiver (m : Method) : Prop where
  fresh : Proper .list .omitted (before m) 12 (ready m)
  listed : metadata m ∈ IntlAPI.methods "ListFormat"
  method : access (ready m) 12 (key m.name) (.object fnId)
  callable : (ready m).node fnId = some (fn functionProto m.name 1)
  entry : ∀ {A : Type} args k, enter (A:=A) (.object 12) args m k = k 12 args (ready m)
  rejects : ∀ {A : Type} args k, enter (A:=A) (.object proto) args m k = some (.typeError,ready m)

theorem receiver (m : Method) : Receiver m := by
  refine ⟨proper (selected ?_) ?_,?_,?_,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  · cases m <;> kernel_rfl
  · cases m <;> kernel_rfl
  · cases m with
    | format => exact .tail _ (.tail _ (.head _))
    | parts => exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact ⟨some ⟨proto,.data (.object fnId) true false true⟩,
      .parent (o:=instanceObject proto) (Heap.node_allocate _ _) rfl rfl
        (.own (o:=owner m) rfl (Object.own_put ..)),.data⟩

end Access
end JsProof.Test262.IntlIterable
