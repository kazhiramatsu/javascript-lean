import FlowClassStringSplitProbeRead

/-! Each split returns a fresh array identity to register for the
    next call. Observations run on the allocation's post-state. -/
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

open StringSplit.SplitFlow (produce produce_effect create_iff)

def row (r : V) (prior : List ObjectId) (c : Call) : Code ObjectId :=
  (invoke r c.args).bind fun xs => (produce xs).bind fun i =>
    (brand prior i).bind fun _ => (examine i r c.test).bind fun _ => .done i

def One (r : V) (prior : List ObjectId) (c : Call) (h : World) (i : ObjectId) (u : World) : Prop :=
  ∃ xs t w, Called h r c.args xs t ∧ Created t xs i w ∧
    (∃ o, w.node i = some o ∧ StringSplit.Dense o xs) ∧
    Arrays.Classifies (marked i prior) w (.object i) (.normal true) ∧ Observed w i r xs c.test u

theorem row_iff {r prior c h i u} :
    Runs machine (row r prior c) h i u ↔ One r prior c h i u := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨xs,t,sent,rest⟩
    obtain ⟨id,w,alloc,rest⟩ := Flow.Linear.joined.mp rest
    rw [produce_effect,create_iff] at alloc
    obtain ⟨_,_,tag,last⟩ := Runs.bind_iff.mp rest
    cases Option.some.inj ((Flow.Linear.runs_iff.mp tag).symm.trans
      (Flow.Linear.runs_iff.mp (brand_runs alloc prior)))
    obtain ⟨_,_,seen,done⟩ := Runs.bind_iff.mp last
    cases done
    exact ⟨_,_,_,invoke_iff.mp sent,alloc,StringSplit.unchanged alloc,branded alloc prior,
      (examine_iff alloc).mp seen⟩
  rintro ⟨xs,t,w,sent,alloc,_,_,seen⟩
  exact ⟨_,_,invoke_iff.mpr sent,Flow.Linear.joined.mpr
    ⟨i,w,(produce_effect ..).trans (create_iff.mpr alloc),
      .bind (brand_runs alloc prior) (.bind ((examine_iff alloc).mpr seen) .done)⟩⟩

end JsProof.Test262.StringSplitProbe.ProbeFlow
