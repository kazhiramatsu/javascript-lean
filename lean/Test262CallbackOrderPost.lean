import Test262CallbackOrderWrite

/-!
The extra readback is a stronger postcondition than the source string test. Inspect every written index and its attributes directly on the post-sort receiver, together with the original array prototype and writable length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallbackOrder
open Objects
open GeneratorMeta (V num key fn ascii unpack repack)
open FunctionReturn (Frame enter)
open Values (Number Text)
open SortScripts (Realm State)
open Objects.ArraySort (Keyer SortKey le)

def cells (o : Object) : Nat → List V → Bool
  | _,[] => true
  | i,v::tail =>
    decide (o.own (Assign.indexKey i) = some (.fresh v)) && cells o (i+1) tail

def stored (h : Realm) (id : ObjectId) (ns : List Nat) : Bool :=
  match h.node id with
  | none => false
  | some o =>
    decide (Arrays.lengthOf o = some (ns.length,true)) &&
      decide (o.prototype = some ArrayScripts.arrayProto) &&
      cells o 0 (elements ns)

theorem cell_at {o start values} (ok : cells o start values = true)
    (i : Nat) (bound : i < values.length) :
    o.own (Assign.indexKey (start+i)) =
      (Arrays.slot (values.map some) i).map Descriptor.fresh := by
  induction values generalizing start i with
  | nil => cases bound
  | cons v tail ih =>
    rw [cells,Bool.and_eq_true] at ok
    cases i with
    | zero => exact of_decide_eq_true ok.1
    | succ i =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih ok.2 _ (Nat.lt_of_succ_lt_succ bound)

theorem retained {h i ns} (ok : stored h i ns = true) :
    ∃ o, h.node i = some o ∧ Arrays.lengthOf o = some (ns.length,true) ∧
      o.prototype = some ArrayScripts.arrayProto ∧
      ∀ j, j < ns.length →
        o.own (Assign.indexKey j) = (Arrays.slot (slots ns) j).map Descriptor.fresh := by
  unfold stored at ok
  cases hit : h.node i <;> rw [hit] at ok
  · cases ok
  rename_i o
  change (_ && _ && _) = true at ok
  rw [Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨o,rfl,of_decide_eq_true ok.1.1,of_decide_eq_true ok.1.2,?_⟩
  intro j bound
  have small : j < (elements ns).length := by rw [elements,List.length_map]; exact bound
  have read := cell_at ok.2 j small
  rw [Nat.zero_add] at read
  exact read

end JsProof.Test262.CallbackOrder
