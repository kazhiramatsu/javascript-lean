import Test262IntlConstructionRealm
import Test262SymbolIdentity
import ObjectHasInstance

/-!
Ordinary constructor prototype selection, inherited @@hasInstance
and the first prototype link. This projection is independent of the
locale-sensitive service payload. Input acceptance is proved separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplay
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service)
open GeneratorMeta (fn)
open IntlConstruction (functionProto plain proto ctor initial bound ops calls access read reads
  selected Selected)

def instanceKey := Key.symbol Symbols.Constant.hasInstance.id
def method := 11
def functionBase :=
  ((plain.put (key "call") (.data (.object IntlConstruction.callId) true false true)).put
   instanceKey (.data (.object method) false false false))

def realm (s : Service) : Store :=
  (((initial s).setNode functionProto functionBase).allocate
    (fn functionProto "[Symbol.hasInstance]" 1)).2

def attached (s : Service) := (realm s).allocate (ConstructorRealm.instanceObject proto)

def ordinary : HasInstance.Ops Unit where
  callable _ i := decide (i = ctor)
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := Objects.get calls h i (key "prototype") (.object i) h.nodes.length
  walk := HasInstance.ordinaryWalk

def available (s : Service) :=
  bound s (realm s) && read (attached s).2 ctor instanceKey (.object method) &&
    read (attached s).2 ctor (key "prototype") (.object proto)

structure Instance (s : Service) : Prop where
  selected : Selected s (realm s)
  allocated : Intl.instanceAt (ops (realm s)) (fun _ => proto) ctor (realm s) =
    some (.normal (attached s).1,(attached s).2)
  fresh : (realm s).node (attached s).1 = none
  hook : access (attached s).2 ctor instanceKey (.object method)
  inherited : access (attached s).2 ctor (key "prototype") (.object proto)
  isInstance : HasInstance.ResultOf ordinary (attached s).2 (.object ctor)
    (.object (attached s).1) (.normal true,(attached s).2)
  parent : ∀ boxes, Lineage.objectGet boxes (attached s).2 (.object (attached s).1) =
    some (.normal (.object proto),(attached s).2)
  branded : ∀ old, Intl.initialized (Intl.register old (attached s).1 s)
    s.name (.object (attached s).1) = true

theorem instanceOf {s : Service} (ok : available s = true) : Instance s := by
  rw [available,Bool.and_eq_true,Bool.and_eq_true] at ok
  have chosen := selected ok.1.1
  refine ⟨chosen,?_,Heap.allocate_fresh _ (ConstructorRealm.instanceObject proto),
    reads ok.1.2,reads ok.2,?_,?_,fun old => Intl.initialized_here old _ _⟩
  · have slot : Get (ops (realm s)).calls (realm s) ctor ConstructorRealm.protoKey (.object ctor)
        (ops (realm s)).fuel (.normal (.object proto),realm s) := chosen.prototype
    have result := ConstructorRealm.own_object (fallback:=fun _ => proto) slot
    rw [Intl.instanceAt,result]
    rfl
  · apply HasInstance.run_iff.mp
    have prototype := get_iff.mp (reads ok.2)
    change (Objects.get calls (attached s).2 ctor (key "prototype") (.object ctor)
      (attached s).2.nodes.length).bind (HasInstance.next ordinary (attached s).1) = _
    rw [prototype]
    rfl
  · intro boxes
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨_,Heap.node_allocate (realm s) (ConstructorRealm.instanceObject proto),rfl⟩

end JsProof.Test262.IntlDisplay
