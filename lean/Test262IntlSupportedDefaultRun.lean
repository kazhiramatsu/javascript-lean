import Test262IntlSupportedDefaultReceiver
import Test262IntlSupportedDefaultRead
import Test262IntlSupportedDefaultLoop
import Test262IntlSupportedListsRows
import ObjectIntlArrayTaint

/-!
Default locale values may vary between calls, as may lookup and
best-fit support. Neither can increase the returned array beyond
one element. The result observations never need a particular locale.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedDefault
open Values Objects


open Intl.ResolvedRequest (Response Resolution)
open Intl.ResolvedRequest.Taint (home)
open Intl.Filter (Choice Match)
open Intl.Options (every Each each)
open Intl.Locales (text)
open IntlSupportedLists (chosen label used)

structure Row (d : Resolution) (n : Nat) (dirty : Bool) (c : Choice) (m : Match) : Prop where
  response : Response d n (home dirty) c m
  observed : PropertiesOf (c.ready (d.home (home dirty) n)) (d.subset c m)

def Checked (dirty : Bool) (n : Nat) (c : Choice) :=
  ∀ (d : Resolution) (m : Match), Row d n dirty c m

theorem checked (dirty : Bool) {n} (small : n+1 ≤ Arrays.maxLength) (c : Choice) :
    Checked dirty n c := by
  intro d m
  have actual := Intl.ResolvedRequest.response d small (home dirty) c m
  exact ⟨actual,properties actual.filtered.created actual.limit⟩

def Matcher (v : Objects.Value) :=
  ∃ c, label v = some c ∧ c ≠ .absent ∧ c.property = v ∧ Checked true 1 c

theorem matched : ∀ v, chosen v = true → Matcher v := by
  intro v ok
  obtain ⟨c,eq,explicit,read,_⟩ := used v ok
  exact ⟨c,eq,explicit,read,checked _ (by decide) _⟩

def verify : Program → Bool
  | .tainted xs => every (xs.map text) chosen
  | _ => true

def Observed : Program → Prop
  | .duplicates dirty => Checked dirty 1 .absent
  | .tainted xs => Each (xs.map text) chosen Matcher
  | .properties => Checked false 0 .absent

structure Passed (p : Program) : Prop where
  helper : IntlSupportedLists.Helper
  resolved : ∀ s ∈ IntlConstruction.roster, ∀ d, Receiver s d
  pollution : Intl.ResolvedRequest.Taint.Installed
  calls : Observed p

theorem verified {p} (ok : verify p = true) : Passed p := by
  refine ⟨IntlSupportedLists.helper,receiver,Intl.ResolvedRequest.Taint.installed,?_⟩
  cases p with
  | duplicates dirty => exact checked dirty (n:=1) (by decide) .absent
  | tainted => exact each ok matched
  | properties => exact checked false (n:=0) (by decide) .absent
end JsProof.Test262.IntlSupportedDefault
