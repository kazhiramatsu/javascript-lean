import FlowClassStringSplitProbeFields
import FlowClassTagBrand

/-! Test Array.isArray through the fresh allocation's brand slot,
    and derive the length assertion from the allocated array's length.
    Whole-result assertions reuse the standard dense-array checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplitProbe.ProbeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine expectTrue Confirms effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Values (Text Datum)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect args_effect asText)
open StringSplit (splitFn splitKey Created)
open StringSplit.SplitFlow (load load_effect lookup_iff setup collect)

def brand (prior : List ObjectId) (i : ObjectId) : Code Unit :=
  (Flow.OrdinaryTag.brand (marked i prior) i 1).bind fun b =>
    expectTrue (decide (b = .normal true))

theorem brand_runs {h xs i w} (allocated : Created h xs i w) (prior : List ObjectId) :
    Runs machine (brand prior i) w () w := by
  obtain ⟨o,node,_⟩ := StringSplit.unchanged allocated
  have yes : (marked i prior).array w i = true := by
    rw [marked]
    dsimp only
    rw [decide_eq_true rfl]
    rfl
  rw [Flow.Linear.runs_iff,brand,sequence,Flow.OrdinaryTag.brand_effect,Arrays.inspect,node]
  dsimp only
  rw [ite_eq_left yes]
  exact Flow.Linear.runs_iff.mp ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)

def lengthCheck (i : ObjectId) (r : V) (b : Bound) : Code Unit :=
  .read fun h => fetch (h.node i) fun o => fetch (Arrays.lengthOf o) fun size =>
    expectTrue (b.holds h r size.1)

theorem length_iff {h xs i w r b t} (allocated : Created h xs i w) :
    Runs machine (lengthCheck i r b) w () t ↔ Sized w r xs.length b ∧ t = w := by
  obtain ⟨o,node,dense⟩ := StringSplit.unchanged allocated
  rw [lengthCheck,Runs.read_iff,node]
  change Runs machine (fetch (Arrays.lengthOf o) fun size =>
    expectTrue (b.holds w r size.1)) w () t ↔ _
  rw [dense.2.2.1]
  exact (Confirms.test ..).run.trans (and_congr_left' sized_iff)

def examine (i : ObjectId) (r : V) : Observation → Code Unit
  | .whole test => StringSplit.SplitFlow.confirm i r test
  | .sample b xs =>
    (lengthCheck i r b).bind fun _ => Flow.Series.compile (field r i) xs

theorem examine_iff {h xs i w r obs t} (allocated : Created h xs i w) :
    Runs machine (examine i r obs) w () t ↔ Observed w i r xs obs t := by
  constructor
  · intro ran
    cases obs with
    | whole test =>
      obtain ⟨yes,rfl⟩ := (StringSplit.SplitFlow.confirm_effect allocated r test).run.mp ran
      exact .whole (StringSplit.SplitFlow.compared_iff.mp yes)
    | sample =>
      obtain ⟨_,_,size,seen⟩ := Runs.bind_iff.mp ran
      obtain ⟨ok,rfl⟩ := (length_iff allocated).mp size
      exact .sample ok (fields_iff.mp seen)
  intro done
  cases done with
  | whole seen =>
    exact (StringSplit.SplitFlow.confirm_effect allocated r _).run.mpr
      ⟨StringSplit.SplitFlow.compared_iff.mpr seen,rfl⟩
  | sample size seen =>
    exact .bind ((length_iff allocated).mpr ⟨size,rfl⟩) (fields_iff.mpr seen)

end JsProof.Test262.StringSplitProbe.ProbeFlow
