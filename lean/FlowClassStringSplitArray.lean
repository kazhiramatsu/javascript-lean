import FlowClassStringSplitCall

/-! Allocate dense fields, then check the inherited array constructor.
    The later comparison reads the object by identity rather than
    reusing the list of pieces as the observed result. -/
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

def produce (xs : List Text) : Code ObjectId :=
  fetch (Arrays.literal (some 1) (slots xs)) fun o =>
    (allocate o).bind fun i =>
      (get i (key "constructor")).bind fun
      | .normal f => insist (decide (f = arrayFn)) (.done i)
      | _ => .blocked "missing array constructor"

theorem produce_effect (xs h) : effect (produce xs) h = create h xs := by
  rw [produce,create]
  apply Reads.visit
  intro o
  rw [sequence,allocate,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  apply receiving (get_effect _ _ _)
  intro result u
  cases result with
  | normal f =>
    dsimp only
    by_cases yes : f = arrayFn
    · rw [decide_eq_true yes,ite_eq_left yes];rfl
    rw [decide_eq_false yes,ite_eq_right yes]
    rfl
  | _ => rfl

theorem create_iff {h xs i u} : create h xs = some (i,u) ↔ Created h xs i u := by
  refine ⟨created,?_⟩
  rintro ⟨o,t,literal,fresh,_,_,_,seen⟩
  rw [create,literal]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [fresh]
  dsimp only
  rw [StringScripts.lookup_iff.mpr seen]
  rfl

def gather (item : Nat → Code Text) (i : Nat) : Nat → Code (List Text)
  | 0 => .done []
  | n+1 => (item i).bind fun value =>
      (gather item (i+1) n).bind fun tail => .done (value :: tail)

theorem gather_from {item : Nat → Code Text} {xs : List Text} {h : World}
    (ok : ∀ j (hj : j < xs.length), effect (item j) h = some (xs[j],h))
    (i n : Nat) (bound : i+n = xs.length) :
    effect (gather item i n) h = some (xs.drop i,h) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at bound
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq bound.symm)]
    rfl
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm] at bound
    have small : i < xs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (bound ▸ Nat.le_add_right _ n)
    rw [gather,sequence,ok i small]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih (i+1) bound,← List.getElem_cons_drop small]
    rfl

theorem gather_all {item : Nat → Code Text} {xs : List Text} {h : World}
    (ok : ∀ j (hj : j < xs.length), effect (item j) h = some (xs[j],h)) :
    effect (gather item 0 xs.length) h = some (xs,h) := by
  rw [gather_from ok 0 _ (Nat.zero_add _),List.drop_zero]

end JsProof.Test262.StringSplit.SplitFlow
