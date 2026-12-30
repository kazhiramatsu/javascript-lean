import Test262IntlConstructionRealm
import ObjectIntlSnapshotFresh

/-!
Select one of the three pristine service constructors. Connect
prototype lookup, allocation and the inherited resolvedOptions
method to the generic branded result theorem.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSnapshot
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Snapshot
open IntlConstruction (bound selected Selected ctor proto functionProto initial
  ops calls classPrototype)
open ConstructorRealm (instanceObject)
open GeneratorMeta (fn)

def method := 11
def parent (f : Family) := (classPrototype f.service).put (key "resolvedOptions")
  (.data (.object method) true false true)
def realm (f : Family) : Store :=
  (((initial f.service).setNode proto (parent f)).allocate (fn functionProto "resolvedOptions" 0)).2
def made (f : Family) := (realm f).allocate (instanceObject proto)
def active (f : Family) := Intl.register (fun _ _ => false) (made f).1 f.service

structure Layout (f : Family) (h : Store) : Prop where
  receiver : h.node (made f).1 = some (instanceObject proto)
  constructorPrototype : h.node proto = some (parent f)
  entry : h.node method = some (fn functionProto "resolvedOptions" 0)

def Reaches (f : Family) (h : Store) :=
  Get calls h (made f).1 (key "resolvedOptions") (.object (made f).1) 2
    (.normal (.object method),h)

theorem Layout.reaches {f h} (layout : Layout f h) : Reaches f h :=
  ⟨_,.parent (o:=instanceObject proto) layout.receiver rfl rfl
    (.own (o:=parent f) layout.constructorPrototype (Object.own_put ..)),.data⟩

theorem Layout.save {f h} (layout : Layout f h) {c d brands id} (ok : Returned f c d brands id h) :
    Layout f (afterwards f c d h) :=
  ⟨ok.previous _ _ layout.receiver,ok.previous _ _ layout.constructorPrototype,
    ok.previous _ _ layout.entry⟩

structure Setup (f : Family) (c : Bool) : Prop where
  lookup : Selected f.service (realm f)
  tag : Intl.Canonical.Admitted (Intl.Options.ascii "en-us") (Intl.Options.ascii "en-US")
  inputs : Loaded f (f.input c) (f.slots c)
  newObject : Intl.instanceAt (ops (realm f)) (fun _ => proto) ctor (realm f) =
    some (.normal (made f).1,(made f).2)
  initialized : active f (made f).1 f.service.name = true
  layout : Layout f (made f).2

theorem setup (f : Family) (c : Bool) : Setup f c := by
  have found : Selected f.service (realm f) := selected (by cases f <;> kernel_rfl)
  refine ⟨found,requested,load f c,?_,Intl.initialized_here _ _ _,?_⟩
  · have slot : Get (ops (realm f)).calls (realm f) ctor ConstructorRealm.protoKey (.object ctor)
        (ops (realm f)).fuel (.normal (.object proto),realm f) := found.prototype
    rw [Intl.instanceAt,ConstructorRealm.own_object (fallback:=fun _ => proto) slot]
    rfl
  · exact ⟨Heap.node_allocate _ _,rfl,rfl⟩

structure Cached (f : Family) : Prop where
  constructed : Setup f false
  first : Reaches f (made f).2
  calls : ∀ d, FreshPair f d (active f) (made f).1 (made f).2
  next : ∀ d, Reaches f (afterwards f false d (made f).2)

theorem cached (f : Family) : Cached f := by
  have start := setup f false
  have pair := fun d => freshPair f d start.initialized (made f).2
  exact ⟨start,start.layout.reaches,pair,fun d => (start.layout.save (pair d).first).reaches⟩

end JsProof.Test262.IntlSnapshot
