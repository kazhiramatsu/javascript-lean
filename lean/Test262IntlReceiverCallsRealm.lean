import Test262IntlReceiverCallsSyntax
import Test262IntlConstructionFacts
import Test262Reflexivity

/-!
Each receiver check has a private projection of the active member.
Identity 11 is reserved for a descriptor result. Identities 12–16
hold an ordinary object, an array, a Date prototype and two Date
objects. Only the DisplayNames test can access the independent
DateTimeFormat instance at 19. Its internal slot is present.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlBrand (r plain initial ready)
open ConstructorRealm (instanceObject)

def emptyArray := Arrays.build (some 1) 0 []
def dateObject := instanceObject 14
def dateBase (a : API) : Store :=
  let h := if a.getter then ready a.site else ((initial a.site).allocate plain).2
  let h := (h.allocate plain).2
  let h := (h.allocate emptyArray).2
  (h.allocate plain).2

def before (a : API) : Store :=
  let h := ((dateBase a).allocate dateObject).2
  let h := (h.allocate dateObject).2
  let h := (h.allocate (IntlBrand.function.put (key "prototype")
    (.data (.object 18) false false false))).2
  let h := (h.allocate plain).2
  if a = .displayResult then
    h.setNode r.root ((plain.put (key a.service.name) (IntlBrand.method r.ctor)).put
      (key "DateTimeFormat") (IntlBrand.method 17))
  else h

def scene (a : API) : Store :=
  if a = .displayResult then ((before a).allocate (instanceObject 18)).2 else before a

def slots (a : API) :=
  if a = .displayResult then Intl.register IntlBrand.empty 19 .dateTime else IntlBrand.empty

def ignoreCalls : Calls Unit := fun _ _ _ h => (.typeError,h)
def constructOps : ConstructorRealm.Ops Unit :=
  ⟨ignoreCalls,fun i => if i = 17 then some ⟨0,5⟩ else none,19⟩

theorem foreign :
    IntrinsicOwn.Reads (before .displayResult) r.root (key "DateTimeFormat") (.object 17) ∧
    Intl.Created constructOps (fun _ => 18) .dateTime .omitted 17
      (before .displayResult) 19 (scene .displayResult) ∧
    Intl.initialized (slots .displayResult) "DateTimeFormat" (.object 19) = true ∧
    Intl.initialized (slots .displayResult) "DisplayNames" (.object 19) = false := by
  exact ⟨IntrinsicOwn.HasSlot.read (w:=true) (e:=false) (c:=true)
    ⟨_,rfl,Object.own_put (plain.put (key "DisplayNames") (IntlBrand.method r.ctor)) _ _⟩,Intl.created (by kernel_rfl),rfl,rfl⟩

def ordinary : HasInstance.Ops Unit where
  callable _ i := decide (i = r.ctor)
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := Objects.get ignoreCalls h i (key "prototype") (.object i) h.nodes.length
  walk := HasInstance.ordinaryWalk

def ops (legacy : SymbolId) (call : Calls Unit) : Intl.Legacy.Ops Unit where
  ctor := r.ctor
  ordinary := ordinary
  legacy := legacy
  lookup h i k := Objects.get call h i k (.object i) h.nodes.length

theorem array_value : Arrays.literal (some 1) [] = some emptyArray := rfl
end JsProof.Test262.IntlReceiverCalls
