import ObjectIntlResolveOrder
import ObjectIntlCanonicalEffect
import Test262IntlConstructionFacts
import Test262Reflexivity
import Test262SymbolIdentity
import Test262BigIntConversionCast

/-!
All DisplayNames constructions canonicalize the same locales object.
The options check is deliberately later and cannot explain a thrown
valueOf or a rejected Symbol or BigInt length. Capture observable
gets and calls as well as all intermediate property updates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl
open Intl.Canonical
open Intl.Canonical.Effect (Memory Log log ordinary Event)
open Intl.Resolve (Continue)
open ConstructorRealm (instanceObject protoKey)
open Conversion (valueOfKey toStringKey)
open Assign (lengthKey)

def idCtor := 11
def proto := 5
def errProto := 8
def testError := 12
def receiver := 3
def marker := (instanceObject errProto).put (key "message") (.fresh (str ""))
def generic := instanceObject proto
def exoticKey := Key.symbol Symbols.Constant.toPrimitive.id
def desc (fn : ObjectId) := Descriptor.fresh (.object fn)
def ctor := ordinary.put protoKey (.data (.object proto) false false false)
def parent : Object := {properties:=[(valueOfKey,.data (.object 9) true false true)]}
def initial (obj : Object) : Memory :=
  ⟨[parent,ordinary,ordinary,obj,ordinary.put valueOfKey (desc 10),ordinary,ordinary,
    Effect.wrapper,ordinary.put (key "constructor") (.data (.object testError) true false true),
    ordinary,ordinary,ctor,ordinary,ordinary,ordinary],[]⟩

def raise (h : Memory) : Outcome Log V :=
  (.throwValue (.object h.nodes.length),(h.allocate marker).2)

def getter : Calls Log := fun fn self args h =>
  if fn = 6 ∧ self = .object receiver ∧ args = [] then raise (log h (.call fn self args))
  else (.typeError,h)

def conversion : Conversion.Operations Log where
  get h i k := Objects.get Effect.reject (log h (.convert k)) i k (.object i) 2
  callable _ value := match value with
    | .object i => [9,10,13,14].contains i
    | _ => false
  call h fn self args := do
    let .object id := fn | none
    let .object _ := self | none
    let t := log h (.call id self args)
    if id = 9 ∧ args = [] then return (.normal self,t)
    if (id = 10 ∨ id = 13) ∧ args = [] then return raise t
    if id = 14 ∧ args = [str "number"] then return raise t
    none

def options := Effect.ops getter conversion
def props : ConstructorRealm.Ops Log := ⟨Effect.reject,fun _ => none,1⟩
def fallback : ConstructorRealm.Default := fun _ => proto
def openInstance (h : Memory) := (h.allocate generic).2
def allocate (h : Memory) : Prop :=
  Intl.instanceAt props fallback idCtor h = some (.normal h.nodes.length,openInstance h)

def interrupt (h : Memory) (r : Objects.Completion V) (t : Memory) : Prop :=
  ∀ v (next : Continue Log V),
    Intl.Resolve.construct .display props fallback idCtor options (.object receiver) v h next =
      some (r,t)

structure Raised (h t : Memory) (e : ObjectId) : Prop where
  made : allocate h
  atLength : Canonical.Traversed options receiver (openInstance h) (.throwValue (.object e),t)
  object : t.node e = some marker
  caught : Get Effect.reject t e (key "constructor") (.object e) 2
    (.normal (.object testError),t)
  result : interrupt h (.throwValue (.object e)) t

theorem raised {h t : Memory} {e : ObjectId}
    (allocated : allocate h)
    (stop : Canonical.scan options receiver (openInstance h) = some (.throwValue (.object e),t))
    (node : t.node e = some marker) (parentNode : t.node errProto =
      some (ordinary.put (key "constructor") (.data (.object testError) true false true))) :
    Raised h t e := by
  have direct : Canonical.collectInput options (openInstance h) (.object receiver) =
      some (.throwValue (.object e),t) := stop
  exact ⟨allocated,Canonical.scan_iff.mp stop,node,⟨_,.parent node rfl rfl
    (.own parentNode (Object.own_put ..)),.data⟩,fun v next =>
      Intl.Resolve.raised allocated direct .display v next⟩

structure Rejected (h t : Memory) : Prop where
  made : allocate h
  atLength : Canonical.Traversed options receiver (openInstance h) (.typeError,t)
  result : interrupt h .typeError t

theorem rejected {h t : Memory} (allocated : allocate h)
    (stop : Canonical.scan options receiver (openInstance h) = some (.typeError,t)) :
    Rejected h t := by
  have direct : Canonical.collectInput options (openInstance h) (.object receiver) =
      some (.typeError,t) := stop
  exact ⟨allocated,Canonical.scan_iff.mp stop,fun v next =>
    Intl.Resolve.rejected allocated direct .display v next⟩

end JsProof.Test262.IntlLocaleLength
