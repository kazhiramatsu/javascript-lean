import Test262IntlLocaleShapesRead
import Test262IntlLegacyRealm
import ObjectArrayDenseTrace

/-!
The calls and constructions agree for either legacy-constructor mode.
The actual Intl namespace fails OrdinaryHasInstance, and null as the
locales argument aborts before option preparation. Pair inputs are
modelled relative to a fresh argument heap for each invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleShapes
open Values Objects


open Intl.LocaleShapes
open Intl.OptionBox (fields)
open IntlConstruction (root ctor)
open IntlLegacy (ownOps withReceiver receiverId)
open ArrayCallback.Dense (buffer)
abbrev V := Objects.Value
abbrev Entry := Intl.LocaleShapes.Shape × Intl.LocaleShapes.Shape

def target (p : Program) : Option ObjectId := if p.construct then some ctor else none
def self (p : Program) : V := if p.construct then .undef else .object root

structure Dispatch (p : Program) : Prop where
  selected : IntlLegacy.Ready p.service
  reached : ∀ (args : List V) (h : Heap Unit) (A : Type)
    (k : ObjectId → V → List V → Heap Unit → Option (Outcome Unit A)),
    Intl.invoke p.service.service ctor (target p) (self p) args h k = k ctor (self p) args h
  separate : ∀ id mode,
    Intl.Legacy.chain (ownOps id) mode (target p) (self p) receiverId (withReceiver p.service) =
      some (.normal (.object receiverId),withReceiver p.service)

theorem dispatch (p : Program) : Dispatch p := by
  refine ⟨IntlLegacy.ready _,?_,?_⟩
  · intro args h A k
    cases p <;> rfl
  · intro id mode
    cases p with
    | arrayLike | direct => exact Intl.Legacy.unlinked (HasInstance.run_iff.mp rfl)
    | _ => exact Intl.Legacy.constructed ..

def Iterate := ∀ (S : Type) (h : Heap S) call fn proto (objects : Item → ObjectId)
    (success : V → Bool), let rows := roster.map fun x => Objects.Value.object (objects x)
    let (i,t) := h.allocate (buffer proto rows)
    rows.all success = true →
      ArrayCallback.Executes (ArrayCallback.Dense.ops call fn success) t
        (ArrayCallback.Dense.request i fn)
        ⟨.normal .undef,t,ArrayCallback.Dense.events i fn 0 rows⟩

theorem iterate : Iterate := by
  intro S h call fn proto objects success
  dsimp only
  intro ok
  exact ArrayCallback.Dense.executes call fn (h.node_allocate (buffer proto _)) (by change 4 ≤ Arrays.maxLength;decide) ok

def checkPair (r : Entry) := decide (r.1.source.locales = r.2.source.locales)

def verify (p : Program) := decide (p.pairs ≠ []) && p.pairs.all checkPair

structure Passed (p : Program) : Prop where
  enter : Dispatch p
  nonempty : p.pairs ≠ []
  all : ∀ r ∈ p.pairs, ∀ policy call key, key ∈ fields p.service →
    Observed policy call p.service r.1 r.2 (Intl.Options.field key)
  symbols : p = .wrappers → Item.symbol.source.value 0 ≠ Item.symbol.source.value 1
  order : p = .wrappers → Iterate
  denied : p = .wrappers → Intl.Canonical.collectInput Intl.Filter.listAPI
    Intl.Filter.noArguments (.primitive .null) = some (.typeError,Intl.Filter.noArguments)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  exact ⟨dispatch _,ok.1,fun r mem policy call k _ =>
    comparison (of_decide_eq_true (ok.2 r mem)) policy call _ _,fun _ => freshSymbol,
    fun _ => iterate,fun _ => nullFails⟩
end JsProof.Test262.IntlLocaleShapes
