import Test262SmClassBoundRead
import Test262SmArraySubclassPush
import ObjectArrayLiteralIterator

/-!
The dense prefixes in the two independent loop variables. A push first writes the absent numeric slot through ArraySetLength and performs the explicit size write. The bounds justify the exact Number index and occupancy checks through the prototype chain.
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

def prefixValues (n : Nat) : List V := (List.range n).map num
def slot (i : Nat) := Descriptor.fresh (num i)
def extend (o : Object) (i : Nat) :=
  Arrays.withLength (o.put (indexKey i) (slot i)) (i+1) true
def ramp : Nat → Object
  | 0 => SmArrayTarget.image 4 0
  | n+1 => Arrays.withLength (extend (ramp n) n) (n+1) true

structure Shape (n : Nat) : Prop where
  proto : (ramp n).prototype = some 4
  grows : (ramp n).extensible = true
  length : (ramp n).own lengthKey = some (Arrays.lengthDesc n true)
  item (i : Nat) : i < n → (ramp n).own (indexKey i) = some (slot i)
  absent (k : Key) : k ≠ lengthKey → (∀ i, i < n → k ≠ indexKey i) → (ramp n).own k = none

theorem field (n : Nat) {k : Key} (other : k ≠ lengthKey) :
    (ramp (n+1)).own k = ((ramp n).put (indexKey n) (slot n)).own k := by
  rw [ramp,Arrays.length_frame _ _ _ other,extend,Arrays.length_frame _ _ _ other]

theorem shape {n} (small : n ≤ Arrays.maxLength) : Shape n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,(fun _ h => nomatch h),
      fun k other _ => (SmArrayTarget.layout 4 0 (by decide)).2.2 k other⟩
  | succ n ih =>
    have old := ih (Nat.le_of_lt small)
    refine ⟨old.proto,old.grows,Object.own_put _ _ _,?_,?_⟩
    · intro i lt
      have bound := Nat.lt_of_lt_of_le lt small
      rw [field _ (Arrays.indexKey_not_length bound)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | prev
      · exact Object.own_put _ _ _
      · have other : indexKey i ≠ indexKey n := fun eq =>
          Nat.ne_of_lt prev (Arrays.indexKey_injective bound small eq)
        rw [Object.own_put_other _ other]
        exact old.item i prev
    · intro k notLength far
      rw [field _ notLength,Object.own_put_other _ (far n (Nat.lt_succ_self n))]
      exact old.absent k notLength fun i prev => far i (Nat.lt_succ_of_lt prev)

def page (o : Object) : Store := (SmArrayTarget.start.allocate o).2

structure Pushed (n : Nat) (o r : Object) : Prop where
  entry : (page o).node 10 = some o
  method : Get deny (page o) 10 (key "push") (.object 10) 2 (.normal (.object 9),page o)
  length : Get deny (page o) 10 lengthKey (.object 10) 1 (.normal (num n),page o)
  integer : ArraySearch.toLength (ArraySearch.truncate (.ofNat n)) = n
  allowed : n+1 ≤ ArraySearch.limit
  free : Search (page o) 10 (indexKey n) 3 none
  write : Arrays.writeElement o n true (indexKey n) (num n) = (true,extend o n)
  grown : Arrays.lengthOf (extend o n) = some (n+1,true)
  final : Arrays.resize (extend o n) (n+1) (n+1) = (true,r)
  save : (page o).setNode 10 r = page r
  outcome : Get deny (page r) 10 lengthKey (.object 10) 1 (.normal (num (n+1)),page r)

theorem pushed {n : Nat} (room : n < Arrays.maxLength) : Pushed n (ramp n) (ramp (n+1)) := by
  have ok := shape (Nat.le_of_lt room)
  have gap := ok.absent _ (Arrays.indexKey_not_length room) fun i lt eq =>
    Nat.ne_of_lt lt (Arrays.indexKey_injective (Nat.lt_trans lt room) room eq.symm)
  have push := ok.absent (key "push") (by decide)
    fun _ lt => nonindex rfl (Nat.lt_trans lt room)
  have here : (page (ramp n)).node 10 = some (ramp n) := rfl
  have prior : (page (ramp n)).node 4 = some SmArrayTarget.arrayPrototype := rfl
  have root : (page (ramp n)).node 0 = some FunctionNew.root := rfl
  obtain ⟨a,b⟩ := absent_index room
  refine ⟨here,⟨_,.parent here push ok.proto (.own prior rfl),.data⟩,
     ⟨_,.own here ok.length,.data⟩,exact_size (Nat.le_of_lt room),Nat.le_trans room (by decide),
     .parent here gap ok.proto (.parent prior b rfl (.missing root a rfl)),
     ?_,Arrays.length_read _ _ room,Arrays.resize_grow (Nat.le_refl _) _,rfl,
     ⟨_,.own (show (page (ramp (n+1))).node 10 = some (ramp (n+1)) from rfl)
       (shape room).length,.data⟩⟩
  apply Arrays.write_extend (Arrays.indexKey_parses room) (Nat.le_refl n)
  rw [Object.replacement,gap]
  dsimp only
  rw [ok.grows]
  rfl

end JsProof.Test262.SmClassBound
