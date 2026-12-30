import Test262IntlSupportedListsHelper
import ObjectIntlResolved
import Test262Reflexivity
import ObjectIntlResolvedArray

/-!
Resolve the default constructor, inherited resolvedOptions method
and receiver brand. The result projection retains just its own locale
field. It is parametric in every host-supplied resolved identifier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedDefault
open Values Objects


open Intl (Service)
open Intl.Options.Record (result localeKey)
open Intl.ResolvedRequest (Resolution)
open IntlConstruction (ctor proto initial functionProto classPrototype roster
  access bound selected instanceOf Proper proper)
open GeneratorMeta (fn key Store)
open ConstructorRealm (instanceObject)

def metadata (s : Service) : Properties.Method :=
  ⟨["Intl",s.name,"prototype"],"resolvedOptions","resolvedOptions",0⟩
def method := 11
def parent (s : Service) :=
  (classPrototype s).put (key "resolvedOptions") (.data (.object method) true false true)
def before (s : Service) :=
  (((initial s).setNode proto (parent s)).allocate (fn functionProto "resolvedOptions" 0)).2
def made (s : Service) := ((before s).allocate (instanceObject proto)).2
def record (d : Resolution) := result d.tag []
def options (s : Service) (d : Resolution) := ((made s).allocate (record d)).2
def resolve (s : Service) (d : Resolution) :=
  Intl.enter (Intl.register (fun _ _ => false) 12 s) s.name (.object 12) [] (made s) fun _ _ h =>
    let (i,t) := h.allocate (record d)
    some (.normal (.object i : Objects.Value),t)

structure Receiver (s : Service) (d : Resolution) : Prop where
  fresh : Proper s .omitted (before s) 12 (made s)
  listed : metadata s ∈ IntlAPI.methods s.name
  inherited : access (made s) 12 (key "resolvedOptions") (.object method)
  callable : (made s).node method = some (fn functionProto "resolvedOptions" 0)
  entered : resolve s d = some (.normal (.object 13),options s d)
  locale : ∀ call, Get call (options s d) 13 localeKey (.object 13) 1
    (.normal (Intl.Locales.text d.tag),options s d)

def creates (s : Service) :=
  decide (s ≠ .locale) && bound s (before s) && decide (instanceOf s .omitted (before s) = some (12,made s))

theorem receiver (s : Service) (member : s ∈ roster) (d : Resolution) : Receiver s d := by
  have all : roster.all creates = true := by kernel_rfl
  have ok := (Values.checked_all _ _).mp all s member
  rw [creates,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨proper (selected ok.1.2) ok.2,?_,?_,rfl,?_,?_⟩
  · have ne := ok.1.1
    cases s <;> first | exact .tail _ (.head _) | exact False.elim (ne rfl)
  · exact ⟨some ⟨proto,.data (.object method) true false true⟩,
      .parent (o:=instanceObject proto) (Heap.node_allocate _ _) rfl rfl
        (.own (o:=parent s) rfl (Object.own_put ..)),.data⟩
  · rw [resolve,Intl.enter,Intl.register,ite_eq_left rfl,decide_eq_true rfl]
    rfl
  · intro call
    exact ⟨_,.own (Heap.node_allocate (made s) (record d)) (Object.own_put ..),.data⟩

end JsProof.Test262.IntlSupportedDefault
