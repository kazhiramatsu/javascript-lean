import Test262SpreadOps

/-! Exact multiplicity, order and completion. The event stacks expose one
acquisition, one advance/done/value per item and a final advance/done.
Counters give the open interval (start, stop) in ascending order. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpreadScripts
open Spread

def acquisition : List Access := [.capture,.iterator,.method]

def terminal : Nat → List Access → List Access
  | 0, prior => .done :: .advance :: prior
  | n+1, prior => terminal n (.value :: .done :: .advance :: prior)

def interval : Nat → Nat → List Nat
  | _, 0 => []
  | start, n+1 => (start+1) :: interval (start+1) n

theorem interval_length (start count : Nat) : (interval start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih => rw [interval,List.length_cons,ih]

theorem array_collect (original items : List Nat) (actions : List Access) :
    collect (Sequence.array original).ops ⟨(),()⟩ {tail := items,actions}
      (items.length+1) = some ⟨.exhausted,{actions := terminal items.length actions},items⟩ := by
  induction items generalizing actions with
  | nil => rfl
  | cons head tail ih =>
    change (collect (Sequence.array original).ops ⟨(),()⟩
      {tail := tail,actions := .value :: .done :: .advance :: actions}
      (tail.length+1)).map (Receipt.prepend head) = _
    rw [ih]
    rfl

theorem array_run (items : List Nat) :
    (Sequence.array items).run =
      some ⟨.exhausted,{actions := terminal items.length acquisition},items⟩ :=
  array_collect items items acquisition

theorem counter_collect (original start count : Nat) (actions : List Access) :
    collect (Sequence.custom (.counted original (start+count+1))).ops ⟨(),()⟩
      {count := start,actions} (count+1) = some ⟨.exhausted,
        {count := start+count+1,actions := terminal count actions},interval start count⟩ := by
  induction count generalizing start actions with
  | zero =>
    have h : decide (start+1 = start+0+1) = true := decide_eq_true rfl
    apply done_skips_value (pair := ⟨.ok (decide (start+1 = start+0+1)),.ok (start+1)⟩)
      (s₁ := ⟨[],start+1,.advance :: actions⟩)
    · rfl
    · rw [h]
      rfl
  | succ count ih =>
    have more : decide (start+1 = start+(count+1)+1) = false :=
      decide_eq_false (Nat.ne_of_lt (Nat.succ_lt_succ (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))))
    let next := Sequence.custom (.counted original (start+(count+1)+1))
    have item : stepValue next.ops ⟨(),()⟩ {count := start,actions} =
        .item (start+1) {count := start+1,actions := .value :: .done :: .advance :: actions} := by
      apply item_iff.mpr
      refine ⟨⟨.ok (decide (start+1 = start+(count+1)+1)),.ok (start+1)⟩,
        ⟨[],start+1,.advance :: actions⟩,⟨[],start+1,.done :: .advance :: actions⟩,rfl,?_,rfl⟩
      rw [more]
      rfl
    rw [collect,show stepValue (Sequence.custom (.counted original (start+(count+1)+1))).ops
      ⟨(),()⟩ {count := start,actions} = _ from item]
    have add : start + (count+1) = start+1+count := by
      rw [Nat.succ_add,Nat.add_succ]
    rw [add]
    dsimp only
    rw [ih]
    rfl

theorem counted_run (start count : Nat) :
    (Sequence.custom (.counted start (start+count+1))).run = some ⟨.exhausted,
      {count := start+count+1,actions := terminal count acquisition},interval start count⟩ := by
  change collect (Sequence.custom (.counted start (start+count+1))).ops ⟨(),()⟩
    {count := start,actions := acquisition} (start+count+1-start) = _
  rw [show start+count+1-start = count+1 by rw [Nat.add_assoc,Nat.add_sub_cancel_left]]
  exact counter_collect start start count acquisition

end JsProof.Test262.SpreadScripts
