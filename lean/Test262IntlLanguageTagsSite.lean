import Test262IntlConstructionCalls
import Test262IntlLanguageTagsTable
import Test262SymbolIdentity

/-!
Ordinary constructors allocate a fresh, as-yet-unbranded object with
the original prototype. Locale argument failures occur after that
allocation. The static Intl.getCanonicalLocales entry is a function
on the Intl object. It propagates CanonicalizeLocaleList failures.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageTags
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlConstruction (ctor proto initial ops bound selected Selected roster)
open ConstructorRealm (instanceObject)

def started (s : Intl.Service) := ((initial s).allocate (instanceObject proto)).2

structure Entered (s : Intl.Service) : Prop where
  source : Selected s (initial s)
  typeOf : IntrinsicType.typeOf IntlConstruction.callable (.object ctor) = str "function"
  allocated : Intl.instanceAt (ops (initial s)) (fun _ => proto) ctor (initial s) =
    some (.normal (initial s).nodes.length,started s)
  fresh : (initial s).node (initial s).nodes.length = none
  present : (started s).node (initial s).nodes.length = some (instanceObject proto)

theorem entered {s} (ok : bound s (initial s) = true) : Entered s := by
  have resolved := selected ok
  refine ⟨resolved,IntlConstruction.typeofCtor,?_,Heap.allocate_fresh (initial s)
     (instanceObject proto),Heap.node_allocate _ _⟩
  have parent : ConstructorRealm.read (ops (initial s)) ctor (fun _ => proto) (initial s) =
      some (.normal proto,initial s) := ConstructorRealm.own_object resolved.prototype
  rw [Intl.instanceAt,parent]
  rfl

theorem member : ∀ s ∈ roster, Entered s := by
  have all : roster.all (fun s => bound s (initial s)) = true := by rfl
  intro s mem
  exact entered ((Values.checked_all _ _).mp all s mem)

theorem locale : Entered .locale := entered (by rfl)
theorem display : Entered .display := entered (by rfl)

def main : Object := {properties:=[GeneratorMeta.hidden "Intl" (.object 1) true]}
def space : Object := {properties:=[GeneratorMeta.hidden "getCanonicalLocales" (.object 2) true]}
def staticHeap : Store := ⟨[main,space,GeneratorMeta.fn 3 "getCanonicalLocales" 1,{}],()⟩

structure Static : Prop where
  listed : (⟨["Intl"],"getCanonicalLocales","getCanonicalLocales",1⟩ : Properties.Method) ∈
    IntlAPI.methods ""
  namespaceRead : ∀ call, Get call staticHeap 0 (key "Intl") (.object 0) 1
    (.normal (.object 1),staticHeap)
  methodRead : ∀ call, Get call staticHeap 1 (key "getCanonicalLocales") (.object 1) 1
    (.normal (.object 2),staticHeap)
  callable : IntrinsicType.typeOf (fun i => decide (i = 2)) (.object 2) = str "function"

theorem available : Static :=
  ⟨.head _,fun _ => get_iff.mpr (by rfl),fun _ => get_iff.mpr (by rfl),rfl⟩

end JsProof.Test262.IntlLanguageTags
