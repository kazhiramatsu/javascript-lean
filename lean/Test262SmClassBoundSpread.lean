import Test262SmClassBoundPrefix

/-!
Spread looks up both methods and consumes exactly the prefix written so far, followed by one done step. The array survives collection with its own elements and length intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBound
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)

open Assign (lengthKey indexKey)
open SmArraySubclass (nonindex exact_size absent_index)

open SmSuperSpread (Spread symbol)

theorem prefix_length (n : Nat) : (prefixValues n).length = n := by
  rw [prefixValues,List.length_map,List.length_range]

theorem item_append {α : Type} (xs : List α) {i : Nat} {x y : α}
    (hit : ArrayJoin.item (xs++[x]) i = some y) :
    i = xs.length ∧ y = x ∨ ArrayJoin.item xs i = some y := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => cases hit;exact .inl ⟨rfl,rfl⟩
    | succ i => cases hit
  | cons v xs ih =>
    cases i with
    | zero => exact .inr hit
    | succ i =>
      rcases ih (i:=i) hit with ⟨eq,rfl⟩ | prev
      · exact .inl ⟨congrArg Nat.succ eq,rfl⟩
      · exact .inr prev

theorem at_prefix {n i : Nat} {v : V} (ok : ArrayJoin.item (prefixValues n) i = some v) :
    i < n ∧ v = num i := by
  induction n with
  | zero => cases ok
  | succ n ih =>
    have step : prefixValues (n+1) = prefixValues n ++ [num n] := by
      rw [prefixValues,List.range_succ,List.map_append];rfl
    rw [step] at ok
    rcases item_append (prefixValues n) ok with ⟨eq,rfl⟩ | prev
    · rw [prefix_length] at eq
      cases eq
      exact ⟨Nat.lt_succ_self _,rfl⟩
    · exact ⟨Nat.lt_succ_of_lt (ih prev).1,(ih prev).2⟩

def Expanded (o : Object) (n : Nat) :=
  ∃ t, Spread (page o) 10 n (prefixValues n) t ∧ t.heap.node 10 = some o ∧ t.cursor.source = none

theorem expanded {n} (small : n ≤ Arrays.maxLength) : Expanded (ramp n) n := by
  let h := page (ramp n)
  have here : h.node 10 = some (ramp n) := rfl
  have parent : h.node 4 = some SmArrayTarget.arrayPrototype := rfl
  have ok := shape small
  have gap := ok.absent symbol (by decide)
    fun _ lt => nonindex rfl (Nat.lt_of_lt_of_le lt small)
  have path : Search h 10 symbol 2 (some ⟨4,.data (.object 5) true false true⟩) :=
    .parent here gap ok.proto (.own parent rfl)
  have read : Indexed.read h 10 symbol = some (.object 5) := by
    rw [Indexed.read,(path.mono (show 2 ≤ h.nodes.length from Nat.le_trans (show 2 ≤ 11 from by decide) (Heap.node_lt here))).run]
    rfl
  have size : n = 0 + (prefixValues n).length := by rw [Nat.zero_add,prefix_length]
  have room : n ≤ ArraySearch.limit := Nat.le_trans small (by decide)
  have slots : ∀ i v, ArrayJoin.item (prefixValues n) i = some v →
      (ramp n).own (indexKey (0+i)) = some (.fresh v) := by
    intro i v seen
    obtain ⟨lt,rfl⟩ := at_prefix seen
    rw [Nat.zero_add]
    exact ok.item i lt
  obtain ⟨z,steps,keep,done⟩ := Indexed.Literal.suffix SmSuperSpread.layout
    (Heap.allocate_preserves here SmSuperSpread.iterator) ok.length room size slots
  exact ⟨z,⟨read,rfl,steps,by rw [prefix_length];exact Nat.lt_succ_self _⟩,keep,done⟩

def Added (i : Nat) (o r : Object) := Pushed i o r ∧ Expanded r (i+1)

theorem added {n} (room : n < Arrays.maxLength) : Added n (ramp n) (ramp (n+1)) :=
  ⟨pushed room,expanded room⟩

end JsProof.Test262.SmClassBound
