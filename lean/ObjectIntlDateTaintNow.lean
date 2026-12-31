import ObjectIntlDateAccess
import ObjectDateCallNow
import ObjectIntlPrototypeTaintAccess

/-!
ECMA-402 §§11.1.2, 11.3.3 and 11.5.4. The host may supply any valid
UTC millisecond reading. The only observable requirement on its formatter
is that a string be produced without invoking the installed setters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateTaint
open Values (Text)
open Dates.CallNow (Reading)
open PrototypeTaint
open Bound (State brand create getter)

def clock (slots : Slots) (owner : ObjectId) (ops : Strings.Ops Unit) (p : ObjectId)
    (h : Heap Unit) (n : Reading) :=
  DateInput.run slots (.object owner) ops p (.ofInt n.milliseconds) .undef h fun value t =>
    some (DateClip.result p t (DateClip.clipped (DateClip.atMeasure value) none))

theorem tick {slots : Slots} {owner} (hit : slots owner Service.dateTime.name = true)
    (ops p h n) : clock slots owner ops p h n = some (.normal (n.milliseconds,none),h) := by
  rw [clock,DateInput.ready hit,DateInput.argument,ite_eq_left rfl,DateInput.finish,
    Endpoints.Measure.bad,Dates.TimeClip.exact n.valid]
  change some (DateClip.result p h (DateClip.clipped (Dates.TimeClip.run (.ofInt n.milliseconds)) none)) = _
  rw [Dates.TimeClip.exact n.valid]
  rfl

def apply (h : State) (f : ObjectId) (ops : Strings.Ops Unit) (proto : ObjectId)
    (s : Heap Unit) (n : Reading) (render : Int → Text) : Option (Outcome Unit Text) := do
  let some (.date,owner) := h.extra.captures f | none
  let (.normal (ms,none),t) ← clock (brand h) owner ops proto s n | none
  return (.normal (render ms),t)

def Format (ks : List String) : Prop :=
  let s := EmptyOptions.fresh (child ks)
  let h : State := ⟨s.nodes,{}⟩
  ∀ proto fn mode fallback,
    let (owner,t) := create .date proto h
    ∃ f u, getter .date fn mode fallback (.object owner) t = (.normal (.object f),u) ∧
      t.node f = none ∧ u.extra.captures f = some (.date,owner) ∧
      ∀ ops p n render,
        apply u f ops p s n render = some (.normal (render n.milliseconds),s)

theorem format (ks) : Format ks := by
  let s := EmptyOptions.fresh (child ks)
  let h : State := ⟨s.nodes,{}⟩
  intro proto fn mode fallback
  obtain ⟨f,u,g,fresh,cap,brandOk,_⟩ := (DateAccess.received proto fn h).2.2 mode fallback
  refine ⟨f,u,g,fresh,cap,?_⟩
  intro ops p n render
  rw [apply,cap]
  dsimp only
  rw [tick brandOk]
  rfl

end JsProof.Objects.Intl.DateTaint
