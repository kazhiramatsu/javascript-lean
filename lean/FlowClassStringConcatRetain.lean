import FlowClassStringConcatFile
import Test262StringConcatEffect

/-! The concatenated result is discarded. Read the original binding
    after that call and use default-hint conversion of the wrapper,
    preserving the primitive in its StringData slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringConcatEffect.EffectFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect)
open StringCalls.Parser (datum)
open StringConcat (site callSite method initial)
open StringSplitOrder (ops Methods)
open StringSplitOrder.OrderFlow (methods models strings string_models)
open Values (Text Datum)

def launch (b : Box) : Code V :=
  (input (.string true (datum (.text b.value)))).bind fun v =>
    .read fun h => .write (StringCalls.remember b.name v h) (.done v)

theorem launch_iff {b : Box} :
    Runs machine (launch b) initial receiver b.heap ↔
      ∃ t, (StringCalls.Input.string true (datum (.text b.value))).eval initial =
        some (receiver,t) ∧ b.heap = StringCalls.remember b.name receiver t := by
  rw [launch,Flow.Linear.joined]
  constructor
  · rintro ⟨x,t,seen,done⟩
    rw [input_effect] at seen
    rw [Runs.read_iff,Runs.write_iff] at done
    rw [Flow.Linear.runs_iff,Flow.Linear.effect] at done
    have eq := Option.some.inj done
    have e : x = receiver := congrArg Prod.fst eq
    subst x
    exact ⟨t,seen,(congrArg Prod.snd eq).symm⟩
  rintro ⟨t,seen,eq⟩
  exact ⟨receiver,t,(input_effect ..).trans seen,.read (.write (eq.symm ▸ .done))⟩

def inspect (b : Box) : Code Unit :=
  .read fun h => expectTrue (decide (h.extra.read b.name = some receiver) &&
    decide (StringCalls.contents h receiver = some b.value))

def extract := Flow.Coercion.run (methods []) (ops []).toPrimitive none receiver

def keep (b : Box) (z : World) :=
  Runs machine (launch b) initial receiver b.heap ∧
  (∃ d, Runs machine (StringConcat.ConcatFlow.step [] b.call) b.heap d b.heap) ∧
  Runs machine (inspect b) b.heap () b.heap ∧
  Runs machine extract b.heap (.normal (.primitive (.text b.value))) z ∧
  z = b.heap ∧ Runs machine (expectTrue (Harness.strict (.text b.value) (.text b.expected))) z () z

theorem keep_iff {b z} : keep b z ↔ Kept b z := by
  constructor
  · rintro ⟨a,⟨d,c⟩,look,converted,eq,test⟩
    rw [inspect,Runs.read_iff] at look
    have both := ((Confirms.test ..).run.mp look).1
    obtain ⟨binding,slot⟩ := (Bool.and_eq_true ..).mp both
    have same := ((Confirms.test ..).run.mp test).1
    exact ⟨launch_iff.mp a,⟨d,StringConcat.ConcatFlow.models.mp c⟩,of_decide_eq_true binding,
      of_decide_eq_true slot,(Flow.Coercion.converts (models [])).mp converted,
      eq,by rw [same]; rfl⟩
  rintro ⟨a,⟨d,c⟩,binding,slot,converted,eq,same⟩
  have yes : Harness.strict (.text b.value) (.text b.expected) = true := by
    cases hit : Harness.strict (.text b.value) (.text b.expected)
    · rw [hit] at same; cases same
    rfl
  exact ⟨launch_iff.mpr a,⟨d,StringConcat.ConcatFlow.models.mpr c⟩,
    .read ((Confirms.test ..).run.mpr ⟨(Bool.and_eq_true ..).mpr
      ⟨decide_eq_true binding,decide_eq_true slot⟩,rfl⟩),
    (Flow.Coercion.converts (models [])).mpr converted,eq,(Confirms.test ..).run.mpr ⟨yes,rfl⟩⟩

end JsProof.Test262.StringConcatEffect.EffectFlow
