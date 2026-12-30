import Test262IntlRejectSyntax
import Test262IntlConstructionFacts

/-!
A static supportedLocalesOf call resolves an ordinary property of the
selected constructor. Both the constructor itself and this method have
typeof "function". The method must occur in the shared service table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Options (Site)
open IntlConstruction (initial Selected selected bound typeofCtor)

def supportedEntry (s : Intl.Service) : Properties.Method :=
  ⟨["Intl",s.name],"supportedLocalesOf","supportedLocalesOf",1⟩

def method : ObjectId := 11
def slot := Descriptor.data (.object method) true false true
def holder (s : Intl.Service) :=
  (IntlConstruction.constructor s).put (key "supportedLocalesOf") slot
def methodHeap (s : Intl.Service) : Store :=
  let h := (initial s).setNode IntlConstruction.ctor (holder s)
  (h.allocate (GeneratorMeta.fn IntlConstruction.functionProto "supportedLocalesOf" 1)).2

def callMap (id : ObjectId) := IntlConstruction.callable id || decide (id = method)

structure Exposed (s : Intl.Service) : Prop where
  listed : supportedEntry s ∈ IntlAPI.methods s.name
  obtained : ∀ call, Get call (methodHeap s) IntlConstruction.ctor (key "supportedLocalesOf")
    (.object IntlConstruction.ctor) 1 (.normal (.object method),methodHeap s)
  callable : IntrinsicType.typeOf callMap (.object method) = str "function"

theorem exposed {site : Site} (ok : site.allowed = true) : Exposed site.owner := by
  refine ⟨?_,?_,rfl⟩
  · rcases site with ⟨s,b⟩
    cases s <;> first | exact .head _ | cases ok
  · intro call
    have node : (methodHeap site.owner).node IntlConstruction.ctor = some (holder site.owner) := rfl
    exact ⟨some ⟨IntlConstruction.ctor,slot⟩,.own node (Object.own_put ..),.data⟩

def available (s : Site) := s.allowed && bound s.owner (initial s.owner)

structure Available (s : Site) : Prop where
  admitted : s.allowed = true
  service : Selected s.owner (initial s.owner)
  ctorType : IntrinsicType.typeOf IntlConstruction.callable (.object IntlConstruction.ctor) = str "function"
  method : s.supportedLocales = true → Exposed s.owner

theorem present {site} (ok : available site = true) : Available site := by
  rw [available,Bool.and_eq_true] at ok
  exact ⟨ok.1,selected ok.2,typeofCtor,fun _ => exposed ok.1⟩

end JsProof.Test262.IntlReject
