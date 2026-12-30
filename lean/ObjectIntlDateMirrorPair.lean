import ObjectIntlDateMirrorSerialize
import ObjectIntlNumericAbruptCapture
import ObjectIntlNumericAbruptLocaleText
import ObjectIntlDateReceiverMethods

/-!
Single projected heap for constructor exceptions and Date allocation. The direct and delegated exceptions are distinct fresh objects inheriting the same constructor. The continuation law holds for every finite clock reading.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateMirror
open DateReceiver (Method Need)
open NumericAbrupt (Error exception Caught Ready caught extend)

inductive Diagnosed : Issue → Prop where
  | locale : NumericAbrupt.Message.Interpolated x → Diagnosed (.locale x)
  | option : Serialized b → Diagnosed (.options b)

theorem diagnosed (p) : Diagnosed p := by
  cases p with
  | locale x => exact .locale (NumericAbrupt.Message.interpolated x)
  | options b => exact .option (serialized b)

inductive Stops (r : Registry) (p : Issue) : Need → Method → Error → Prop where
  | beforeDefaults : Early r p e → Stops r p required defaults e

abbrev Realm := Dates.World Unit
def initial : Realm := ⟨NumericAbrupt.base,fun _ => none⟩
def raise (w : Realm) (e : Error) := w.push (exception e) none
def dated (w : Realm) (proto : ObjectId) (clock : Dates.CallNow.Reading) :=
  DateReceiver.allocated w proto (.finite clock.milliseconds)

theorem advanced {w t : Realm} (h : w.extendsHeap t) (ok : Ready w.heap) : Ready t.heap :=
  ⟨(h.2 _ _ ok.type).1,(h.2 _ _ ok.range).1,
    (h.2 _ _ ok.typeFunction).1,(h.2 _ _ ok.rangeFunction).1⟩

structure Pair (r : Registry) (method : Method) (p : Issue) (w : Realm)
    (proto : ObjectId) (clock : Dates.CallNow.Reading) : Prop where
  reference : Stops r p .any .date p.error
  caughtFirst : Caught w.heap p.error
  message : Diagnosed p
  forwarded : ∀ args k,
    let first := raise w p.error
    let after := dated first proto clock
    DateReceiver.run method after (.object first.heap.nodes.length) args k =
      k method.need method clock.milliseconds args after
  delegated : Stops r p method.need method p.error
  caughtLast : Caught (dated (raise w p.error) proto clock).heap p.error
  distinct : NumericAbrupt.identity w.heap ≠
    NumericAbrupt.identity (dated (raise w p.error) proto clock).heap
  same : Identity.same (.object p.error.ctor) (.object p.error.ctor) = true

theorem pair {r p w} (bad : Early r p (Issue.error p))
    (ready : Ready (Dates.World.heap w)) (m proto clock) : Pair r m p w proto clock := by
  have x := caught ready p.error
  have kept : (raise w p.error).extendsHeap (dated (raise w p.error) proto clock) :=
    ((raise w p.error).pushed (DateReceiver.freshDate proto) (some (.finite clock.milliseconds))).2.2.2
  have y := caught (advanced kept x.keep) p.error
  refine ⟨.beforeDefaults bad,x,diagnosed p,DateReceiver.current _ _ _ m,
    .beforeDefaults bad,y,?_,(Identity.same_iff _ _).mpr rfl⟩
  intro eq
  have blank := y.fresh
  rw [←Value.object.inj eq,(kept.2 _ _ x.own).1] at blank
  cases blank

end JsProof.Objects.Intl.DateMirror
