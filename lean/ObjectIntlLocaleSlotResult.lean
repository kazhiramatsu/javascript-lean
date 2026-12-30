import ObjectIntlLocaleSlotVisit

/-!
The shared dense operation is valid for every ordinary heap and
conversion callback. Singletons and arrays differ only in how the
input array is obtained. Each output is a fresh array with indexed Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleSlot
open Values (Text)
open Canonical (Tags add)
open ArrayCallback.Dense (base buffer)
open Outcome (after)
variable {S : Type}

def invoke (r : Registry) (call : Calls S) (ops : Strings.Ops S)
    (h : Heap S) (p i : ObjectId) : Option (Outcome S Value) :=
  if (r i).isSome then
    let (id,t) := h.allocate (buffer (some p) [.object i])
    after (scan call ops r id t) (Canonical.produce p)
  else
    after (ArraySearch.toObject (base call) h (.object i)) fun k t =>
      after (scan call ops r k t) (Canonical.produce p)

structure Output (r : Registry) (xs : List Value) (result : Tags) : Prop where
  path : Visit r [] xs result
  unique : result.Nodup
  live : ∀ {S} (h : Heap S) p, Canonical.Created p h result
  array : ∀ {S} (h : Heap S) p i call ops,
    h.node i = some (buffer (some p) xs) → r i = none →
      invoke r call ops h p i = some (Canonical.normal p h result)
  single : ∀ {S} (h : Heap S) p i call ops,
    xs = [.object i] → (r i).isSome = true →
      invoke r call ops h p i =
        some (Canonical.normal p (h.allocate (buffer (some p) xs)).2 result)

def checked (r : Registry) (xs : List Value) (ys : Tags) :=
  decide (xs.length ≤ Arrays.maxLength ∧ ys.length ≤ Arrays.maxLength) &&
    decide (collect r [] xs = some ys)

theorem output {r xs ys} (ok : checked r xs ys = true) : Output r xs ys := by
  rw [checked,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have visits := visited ok.2
  refine ⟨visits,visits.distinct .nil,fun h p => Canonical.created p h ok.1.2,?_,?_⟩
  · intro S h p i call ops node unmarked
    rw [invoke,unmarked]
    change after (scan call ops r i h) _ = _
    rw [traversed call ops node ok.1.1 ok.2]
    exact (Canonical.created p h ok.1.2).returned
  · intro S h p i call ops singleton marked
    subst xs
    rw [invoke,marked]
    have node := h.node_allocate (buffer (some p) [.object i])
    refine Eq.trans (congrArg (fun term => after term (Canonical.produce p))
      (traversed call ops node ok.1.1 ok.2)) ?_
    exact (Canonical.created p _ ok.1.2).returned

end JsProof.Objects.Intl.LocaleSlot
