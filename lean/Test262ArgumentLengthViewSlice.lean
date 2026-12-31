import Test262ArgumentLengthViewLocal

/-! Retain the precise Number-to-string branch and the host assumption for the single locale-sensitive observable. The second cell survives without being visited. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def View.joinedAs (v : View) (strict : Bool) : Prop :=
  let y := num v.second
  let h := heap (joined strict y)
  Objects.Properties.Applied (actual strict [num 1,y]) lengthKey (descriptor 1) (shortened strict y) ∧
  getFrom (shortened strict y) (indexKey 1) y ∧
  Objects.set inert (heap (shortened strict y)) subject ArrayJoin.joinKey (.object joinId)
    (.object subject) 2 = some (.normal true,h) ∧
  NumberText.render (.ofNat 1) = some v.expected ∧
  ArrayJoin.Stringifies dispatch h (.object subject) (.normal (string v.expected),h)

def View.localizedAs (v : View) (strict : Bool) : Prop :=
  let y := num v.second
  let h := heap (shortened strict y)
  Objects.Properties.Applied (actual strict [num 1,y]) lengthKey (descriptor 1) (shortened strict y) ∧
  getFrom (shortened strict y) (indexKey 1) y ∧
  ∀ sep one, one = [49] →
    ArrayLocale.Ran (localized one) h (.object subject) sep [.undef,.undef]
      (.normal v.expected,h) 1

def check (p : Program) := p.localCount.ok && p.apply.ok &&
  decide (p.join.expected = [49]) && decide (p.locale.expected = [49])

def Verified (p : Program) :=
  ∀ strict, p.localCount.Checks strict ∧ p.apply.Checks strict ∧
    p.join.joinedAs strict ∧ p.locale.localizedAs strict

theorem joinedAs {v : View} (ok : v.expected = [49]) (strict) :
    v.joinedAs strict := by
  unfold View.joinedAs
  rw [ok]
  exact ⟨applied ..,still_there ..,assigned ..,decimal_one,stringified ..⟩

theorem localizedAs {v : View} (ok : v.expected = [49]) (strict) :
    v.localizedAs strict := by
  refine ⟨applied ..,still_there ..,?_⟩
  intro sep one observed
  rw [ok,observed]
  exact locale _ _ _ _ (by decide)

end JsProof.Test262.ArgumentLengthView
