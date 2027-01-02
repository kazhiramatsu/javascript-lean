import FlowClassStringSplitProbeExpected

/-! A sampled read can target a missing index. Get is applied
    before computing the expected value, including its own possible call. -/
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

def field (r : V) (i : ObjectId) (sample : Nat × Element) : Code Unit :=
  (load (.object i) (Assign.indexKey sample.1)).bind fun
  | .normal v => (expected r sample.2).bind fun d =>
      expectTrue (decide (sample.1 < Arrays.maxLength ∧ v = .primitive d))
  | _ => .blocked "abrupt indexed read"

theorem field_iff {r i k e h t} :
    Runs machine (field r i (k,e)) h () t ↔
      ∃ d, k < Arrays.maxLength ∧
        StringSplit.Lookup h (Assign.indexKey k) (.primitive d) (.object i) h ∧
        Expected h r e d t := by
  rw [field,Flow.Linear.joined]
  constructor
  · rintro ⟨reply,s,get,rest⟩
    cases reply with
    | normal v =>
      obtain ⟨d,u,eval,ok⟩ := Runs.bind_iff.mp rest
      obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp ok
      obtain ⟨lt,rfl⟩ := of_decide_eq_true yes
      have hit := lookup_iff.mp ((load_effect ..).symm.trans get)
      cases StringSplit.stable hit
      exact ⟨d,lt,hit,expected_iff.mp eval⟩
    | _ => cases rest
  rintro ⟨d,lt,read,eval⟩
  exact ⟨_,_,(load_effect ..).trans (lookup_iff.mpr read),
    .bind (expected_iff.mpr eval) ((Confirms.test ..).run.mpr ⟨decide_eq_true ⟨lt,rfl⟩,rfl⟩)⟩

theorem fields_iff {r i xs h t} :
    Runs machine (Flow.Series.compile (field r i) xs) h () t ↔ Inspected r i xs h t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun seen => by cases seen; rfl⟩
  | cons pair xs ih =>
    obtain ⟨k,e⟩ := pair
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,one,rest⟩
      obtain ⟨_,lt,hit,eval⟩ := field_iff.mp one
      exact .cons lt hit eval (ih.mp rest)
    intro seen
    cases seen with
    | cons lt hit eval rest => exact ⟨_,field_iff.mpr ⟨_,lt,hit,eval⟩,ih.mpr rest⟩

end JsProof.Test262.StringSplitProbe.ProbeFlow
