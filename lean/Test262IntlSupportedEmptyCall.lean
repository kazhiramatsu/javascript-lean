import Test262IntlRejectSite
import ObjectIntlTrials
import ObjectIntlFilterVisit
import ObjectFunctionDispatch
import Test262SymbolIdentity

/-!
In the method lookup projection we fetch Function.prototype.call.
In the receiver-insensitive callee projection the unmodified receiver
and an empty argument list are forwarded. Receiver objects are opaque
to both the passive array iterator and the filter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedEmpty
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl (Service)
open Intl.Options.Trials (Input materialized)
open Intl.Filter (State Match start clean zero)
open IntlConstruction (ctor proto callId)
open IntlReject (method methodHeap)
open Symbols (firstFree)

def receivers (sym : SymbolId) : List V :=
  [.undef,.primitive .null,.primitive (.flag true),.primitive (.text []),
   .symbol sym,.primitive (.number (.ofNat 1)),.object 12,.object ctor,.object proto]

def enabled (_ : Heap State) (i : ObjectId) := decide (i = method)
def list : FunctionDispatch.ListFrom State := fun _ _ => none
def invoke (choose : Match) : FunctionDispatch.Invoke State := fun h i _ args => do
  guard (i = method ∧ args = [])
  let locales ← Intl.Filter.canonical .plain h .omitted
  Intl.Filter.applyFilter .plain .undef h locales choose

structure Extracted (s : Service) : Prop where
  ordinary : ((methodHeap s).allocate IntlConstruction.plain).2.node 12 =
    some IntlConstruction.plain
  prototype : ∀ call, Get call (methodHeap s) ctor (key "prototype") (.object ctor) 1
      (.normal (.object proto),methodHeap s)
  inherited : ∀ call, Get call (methodHeap s) method (key "call") (.object method) 2
      (.normal (.object callId),methodHeap s)
  distinct : ∀ w : Symbols.Constant, w.id ≠ firstFree
  loop : ∀ it, Input it (receivers firstFree)
  forwarded : ∀ this choose, FunctionDispatch.run enabled list (invoke choose) (start .plain)
    this (.call []) (.object method) = some (zero (clean .plain))
  result : Intl.Filter.Defaulted .plain .omitted

theorem extracted (s : Service) : Extracted s := by
  have done := Intl.Filter.defaulted .plain .omitted
  refine ⟨rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,
    fun w => Symbols.fresh_distinct w _ (Nat.le_refl _),
    fun it => materialized it _ (by decide),?_,done⟩
  intro this choose
  rw [FunctionDispatch.nullish (i:=method) rfl (Or.inr (Or.inr rfl))]
  exact done.complete.returned this choose

end JsProof.Test262.IntlSupportedEmpty
