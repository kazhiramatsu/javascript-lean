import FlowClassStringSplitRead

/-! An empty literal result requires an explicit missing element.
    Unit comparisons require charAt on the original receiver to denote
    the intrinsic method before sampling its contents. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplit.SplitFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open Flow.StringProtocol (getV_iff)

def emptyAt (i : ObjectId) : List Text → Code Unit
  | [] => (load (.object i) (Assign.indexKey 0)).bind fun
    | .normal .undef => .done ()
    | _ => .blocked "nonempty result"
  | _ => .done ()

theorem zero_effect (i xs h) : Confirms h (emptyAt i xs) (zero h i xs) := by
  cases xs
  · rw [Confirms,emptyAt,sequence,load_effect,zero]
    cases hit : StringSplit.lookup h (.object i) (Assign.indexKey 0) with
    | none => rfl
    | some pair =>
      rcases pair with ⟨(((_|_|_|_|_|_)|_|_)|_|_),t⟩ <;> try rfl
      cases stable (looked hit)
      rfl
  · rfl

def units (v : V) (xs : List Text) : Code Unit :=
  .read fun h => fetch (StringCalls.contents h v) fun s =>
    (load v (key "charAt")).bind fun
    | .normal f => insist (decide (f = charFn)) <|
      (gather (charAt s) 0 s.length).bind fun chars => expectTrue (decide (xs = chars))
    | _ => .blocked "missing charAt"

theorem units_effect (i v xs h) :
    Confirms h (units v xs) (compare h i v xs .units) := by
  rw [Confirms,units,effect,compare]
  cases StringCalls.contents h v with
  | none => rfl
  | some s =>
    rw [Flow.Linear.lookup]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,load_effect]
    cases seen : StringSplit.lookup h v (key "charAt") with
    | none => rfl
    | some pair =>
      rcases pair with ⟨(f|_|_),t⟩ <;> try rfl
      cases stable (looked seen)
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      by_cases fn : f = charFn
      · rw [decide_eq_true fn,insist,ite_eq_left rfl,sequence,from_subject]
        by_cases equals : xs = chars s
        · rw [ite_eq_left (decide_eq_true ⟨fn,equals⟩)]
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [decide_eq_true equals];rfl
        rw [ite_eq_right (fun yes => equals (of_decide_eq_true yes).2)]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [decide_eq_false equals];rfl
      rw [decide_eq_false fn,ite_eq_right (fun yes => fn (of_decide_eq_true yes).1)]
      rfl

def inspect (i : ObjectId) (v : V) (xs : List Text) : Expected → Code Unit
  | .literal ref => (expectTrue (decide (xs = ref))).bind fun _ => emptyAt i xs
  | .units => units v xs

theorem inspect_effect (i v xs expected h) :
    Confirms h (inspect i v xs expected) (compare h i v xs expected) := by
  cases expected
  · exact (Confirms.test ..).conj (zero_effect ..)
  exact units_effect ..

theorem compared_iff {h i v xs want} :
    compare h i v xs want = true ↔ Compared h i v xs want := by
  refine ⟨compared,?_⟩
  intro proof
  cases proof with
  | literal eq empty =>
    rw [compare,decide_eq_true eq,Bool.true_and]
    cases xs with
    | nil => rw [zero,lookup_iff.mpr (empty rfl)];rfl
    | cons => rfl
  | units contents fn size calls =>
    rw [compare,contents,lookup_iff.mpr fn]
    exact decide_eq_true ⟨rfl,units_equal size calls⟩

end JsProof.Test262.StringSplit.SplitFlow
