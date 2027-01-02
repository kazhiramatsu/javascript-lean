import FlowClassStringRegExpPatch

/-! The matcher lookup follows conversion of the receiver. An accessor failure suppresses pattern conversion, while an own undefined value causes the internal slot to be inspected. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRegExp.RegExpFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State getter matchKey)
open StringScripts.StringFlow (Code standard standard_models assertResult assert_effect observed_iff)
open DescriptorFlow (attributesPlan attributes_effect defineAt installed_iff)
open StringGuard.GuardFlow (literal literal_effect heap)

open Values (Text)

def predicate (slots : List ObjectId) (m : Strings.Search) (s : Text) (i : ObjectId) :
    Code (Strings.Trace State) :=
  Flow.StringPlan.compile (standard (brand slots)) (ops slots)
    (m.plan (text s) [.object i])

theorem predicate_iff {slots m s i h out t} :
    Flow.Runs machine (predicate slots m s i) h out t ↔
      Strings.Executes (ops slots) h (m.plan (text s) [.object i]) out ∧ out.heap = t :=
  Flow.StringPlan.run_iff (standard_models (brand slots))

theorem preempt {slots : List ObjectId} {m : Strings.Search} {s h i}
    (guarded : m.guarded = true) (valid : Strings.allowed s = true)
    (own : Own h i .throwing) :
    let result := Objects.Completion.throwValue (.object h.nodes.length)
    let t := (h.allocate (StringScripts.proto 6)).2
    Flow.Runs machine (predicate slots m s i) h
      ⟨result,t,[.text (text s) (.normal s),.regexp (.object i) (.throwValue (.object h.nodes.length))]⟩ t :=
  predicate_iff.mpr ⟨Strings.run_iff.mp (getter_ends_call guarded valid own slots),rfl⟩

theorem fallback_reject {slots : List ObjectId} {m : Strings.Search} {s h i}
    (guarded : m.guarded = true) (valid : Strings.allowed s = true)
    (own : Own h i .undef) (tagged : slots.contains i = true) :
    Flow.Runs machine (predicate slots m s i) h
      ⟨.typeError,h,[.text (text s) (.normal s),.regexp (.object i) (.normal true)]⟩ h := by
  have found := fallback own slots
  rw [tagged] at found
  exact predicate_iff.mpr ⟨Strings.run_iff.mp (rejection_ends_call guarded valid found),rfl⟩

def observe (slots : List ObjectId) (i : ObjectId) (b : Block) : Code Unit :=
  (change i b.change).bind fun _ =>
  (predicate slots b.method b.subject i).bind fun out => assertResult out.result b.expected

theorem observe_iff {slots i b h t} :
    Flow.Runs machine (observe slots i b) h () t ↔
      ∃ u out, Patched h i b.change u ∧
        Strings.Executes (ops slots) u (b.method.plan (text b.subject) [.object i]) out ∧
        Strings.Effects (ops slots) u out.events out.result out.heap ∧
        StringScripts.Observed out b.expected ∧ t = out.heap := by
  rw [observe,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,patched,rest⟩
    obtain ⟨out,_,executed,seen⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨ran,rfl⟩ := predicate_iff.mp executed
    obtain ⟨ok,last⟩ := (assert_effect out b.expected).run.mp seen
    exact ⟨u,out,change_iff.mp patched,ran,Strings.effects ran,observed_iff.mp ok,last⟩
  rintro ⟨u,out,patched,ran,_,ok,rfl⟩
  exact ⟨_,_,change_iff.mpr patched,Flow.Runs.bind_iff.mpr ⟨out,_,
    predicate_iff.mpr ⟨ran,rfl⟩,(assert_effect out b.expected).run.mpr ⟨observed_iff.mpr ok,rfl⟩⟩⟩

end JsProof.Test262.StringRegExp.RegExpFlow
