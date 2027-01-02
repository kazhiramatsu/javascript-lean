import FlowClassDescriptorDefine
import FlowClassStringCodesShared
import Test262StringRegExpDescriptor

/-! Materialize the attributes object before descriptor conversion. A getter definition allocates a fresh function and installs its throwing body. A literal undefined value remains an ordinary data descriptor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRegExp.DescriptorFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V fire fires allocate)
open PrimitiveHome (key)
open Values (Text)
open Objects.Properties (defineProperty toDescriptor Applied)

def attributesPlan : Attribute → Code ObjectId
  | .undef => allocate (proto 0 [(key "value",.fresh .undef)])
  | .throwing =>
    (allocate (proto 0)).bind fun i =>
    (allocate {}).bind fun fn =>
      .read fun h => .write (h.setNode i (proto 0 [(key "get",.fresh (.object fn))])) <|
      .read fun t => .write {t with extra.bodies := (fn,throwingBody) :: t.extra.bodies} (.done i)

theorem attributes_effect (a h) :
    effect (attributesPlan a) h = some (attributes h a) := by
  cases a <;> rfl

def defineAt (i : ObjectId) (k : Key) (attr : ObjectId) : Code Unit :=
  (Flow.DescriptorEffect.define .object hooks fire 3 (.object i) k (.object attr)).bind fun result =>
    expectTrue (decide (result = .normal (.object i)))

theorem define_iff {i k attr h t} :
    Runs machine (defineAt i k attr) h () t ↔
    defineProperty .object hooks h 3 (.object i) k (.object attr) = some (.normal (.object i),t) := by
  rw [defineAt,Runs.bind_iff]
  constructor
  · rintro ⟨result,_,done,check⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp check
    cases of_decide_eq_true eq
    exact (Flow.DescriptorEffect.define_iff (hooks := hooks) fires ..).mp done
  intro wrote
  exact ⟨_,_,(Flow.DescriptorEffect.define_iff (hooks := hooks) fires ..).mpr wrote,
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

theorem installed_iff {i k attr h t} :
    Runs machine (defineAt i k attr) h () t ↔
      ∃ d u before after, toDescriptor hooks h 3 (.object attr) = some (.normal d,u) ∧
        d.valid = true ∧ u.node i = some before ∧ Applied before k d after ∧
        t.node i = some after ∧ t = u.setNode i after := by
  rw [define_iff]
  refine ⟨Objects.Properties.successful_definition,?_⟩
  rintro ⟨d,u,before,after,desc,_,hit,changed,_,rfl⟩
  rw [defineProperty,desc]
  exact Objects.Properties.applyOne_iff.mpr (.write hit changed)

end JsProof.Test262.StringRegExp.DescriptorFlow
