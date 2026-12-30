import ObjectIntlAvailableMessage

/-!
In addition to length and indexed retrieval, derive the searches and
the string inserted into the final assertion message. The conditional
claim is quantified over the service's resolution and locale matcher.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlAvailable
open Values Objects


open Intl.Availability (Data Response response output ready lookup separator joining)
open Intl.ResolvedRequest (Resolution)
open Intl.Filter (Memory Choice Match)
open Intl.Locales (text)
open ArrayCallback.Dense (base)

structure Checked (d : Resolution) (h : Memory) (c : Choice) (pair : Bool) (m : Match) : Prop where
  selected : Response d h c pair m
  length : ∀ call, Get call (output (ready d h c pair) d.tag) (ready d h c pair).nodes.length
    Assign.lengthKey (.object (ready d h c pair).nodes.length) 1
    (.normal (ArrayCallback.indexValue 1),output (ready d h c pair) d.tag)
  first : ∀ call, Get call (output (ready d h c pair) d.tag) (ready d h c pair).nodes.length
    (Assign.indexKey 0) (.object (ready d h c pair).nodes.length) 1
    (.normal (text d.tag),output (ready d h c pair) d.tag)
  found : ∀ call, ArraySearch.invoke (base call) (output (ready d h c pair) d.tag)
    (Intl.Availability.lookup (ready d h c pair) d.tag) 1 =
    some (.normal (ArrayCallback.indexValue 0),output (ready d h c pair) d.tag)
  absent : pair = true → ∀ call, ArraySearch.invoke (base call) (output (ready d h c pair) d.tag)
    (Intl.Availability.lookup (ready d h c pair) Intl.Availability.zxx) 1 =
    some (.normal (.primitive (.number (.ofInt (-1)))),output (ready d h c pair) d.tag)
  message : ∀ call, ArrayJoin.Executes (joining call) (output (ready d h c pair) d.tag)
    (.object (ready d h c pair).nodes.length) (text separator)
    (.normal d.tag,output (ready d h c pair) d.tag) 1

def Claim (c : Choice) (pair : Bool) :=
  ∀ d m, Data d m c pair → ∀ h, Checked d h c pair m

theorem claim (c : Choice) (pair : Bool) : Claim c pair := by
  intro d m facts h
  have a := response facts h
  have made := a.singleton
  exact ⟨a,made.length,(made.indexed 0 (text d.tag) (Nat.zero_lt_succ _) rfl).2,
    Intl.Availability.found made,
    fun yes call => Intl.Availability.absent made call (facts.separate yes),
    Intl.Availability.joined made d.input⟩

end JsProof.Test262.IntlAvailable
