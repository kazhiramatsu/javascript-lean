import Test262SmArrayTargetCreate
import ObjectArrayDefine

/-!
Dense receiver invariant for one-element pushes. The indexed assignment raises length before push performs its explicit final Set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArraySubclass
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmArrayTarget (image create create_ok)
open Objects.Iteration
open SmSuperDispatch (Invoked)


def idAt (i : Nat) := 13 + i

def slotAt (i : Nat) := Descriptor.fresh (.object (idAt i))

structure Dense (o : Object) (n : Nat) : Prop where
  proto : o.prototype = some 4
  extensible : o.extensible = true
  length : o.own lengthKey = some (Arrays.lengthDesc n true)
  item (i : Nat) : i < n → o.own (indexKey i) = some (slotAt i)
  absent (k : Key) : k ≠ lengthKey → (∀ i, i < n → k ≠ indexKey i) → o.own k = none

theorem empty : Dense (image 4 0) 0 :=
  ⟨rfl,rfl,rfl,(fun _ h => nomatch h),fun k other _ => (SmArrayTarget.layout 4 0 (by decide)).2.2 k other⟩

theorem exact_size {n : Nat} (small : n ≤ Arrays.maxLength) :
    ArraySearch.toLength (ArraySearch.truncate (.ofNat n)) = n := by
  have safe : n ≤ 2^53 := Nat.le_trans small (by decide)
  unfold ArraySearch.truncate
  rw [Values.Number.natural_exact safe]
  dsimp only
  rw [Nat.mul_div_cancel n (Nat.pow_pos (by decide : 0 < 2))]
  exact Nat.min_eq_left (Nat.le_trans small (by decide))

variable {o : Object} {n : Nat}

theorem Dense.size (ok : Dense o n) (small : n ≤ Arrays.maxLength) :
    Arrays.lengthOf o = some (n,true) := by
  rw [Arrays.lengthOf,ok.length]
  change (Arrays.asLength (.ofNat n)).map (fun m => (m,true)) = _
  rw [Arrays.asLength_natural small]
  rfl

theorem nonindex {k : Key} (plain : k.arrayIndex = none) {i : Nat} (small : i < Arrays.maxLength) :
    k ≠ indexKey i := by
  intro eq
  cases plain.symm.trans ((congrArg Key.arrayIndex eq).trans (Arrays.indexKey_parses small))

theorem Dense.methodAbsent (ok : Dense o n) (small : n ≤ Arrays.maxLength)
    {k : Key} (plain : k.arrayIndex = none) (other : k ≠ lengthKey) : o.own k = none :=
  ok.absent k other fun _ lt => nonindex plain (Nat.lt_of_lt_of_le lt small)

theorem Dense.free (ok : Dense o n) (room : n < Arrays.maxLength) :
    o.own (indexKey n) = none :=
  ok.absent _ (Arrays.indexKey_not_length room) fun _ lt eq =>
    Nat.ne_of_lt lt (Arrays.indexKey_injective (Nat.lt_trans lt room) room eq.symm)

def extended (o : Object) (n : Nat) :=
  Arrays.withLength (o.put (indexKey n) (slotAt n)) (n+1) true

def appended (o : Object) (n : Nat) :=
  Arrays.withLength (extended o n) (n+1) true

theorem indexed_write (ok : Dense o n) (room : n < Arrays.maxLength) :
    Arrays.writeElement o n true (indexKey n) (.object (idAt n)) = (true,extended o n) := by
  apply Arrays.write_extend (Arrays.indexKey_parses room) (Nat.le_refl n)
  rw [Object.replacement,ok.free room]
  dsimp only
  rw [ok.extensible]
  rfl

theorem explicit_length (o : Object) (n : Nat) :
    Arrays.resize (extended o n) (n+1) (n+1) = (true,appended o n) :=
  Arrays.resize_grow (Nat.le_refl _) _

theorem appended_read (o : Object) (n : Nat) {k : Key} (other : k ≠ lengthKey) :
    (appended o n).own k = (o.put (indexKey n) (slotAt n)).own k := by
  rw [appended,Arrays.length_frame _ _ _ other,extended,Arrays.length_frame _ _ _ other]

theorem Dense.append (ok : Dense o n) (room : n < Arrays.maxLength) :
    Dense (appended o n) (n+1) := by
  refine ⟨ok.proto,ok.extensible,Object.own_put _ _ _,?_,?_⟩
  · intro i lt
    have small := Nat.lt_of_lt_of_le lt room
    rw [appended_read _ _ (Arrays.indexKey_not_length small)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | prev
    · cases eq;exact Object.own_put _ _ _
    · have other : indexKey i ≠ indexKey n := fun eq =>
        Nat.ne_of_lt prev (Arrays.indexKey_injective small room eq)
      rw [Object.own_put_other _ other]
      exact ok.item i prev
  · intro k notLength far
    rw [appended_read _ _ notLength,Object.own_put_other _ (far n (Nat.lt_succ_self n))]
    exact ok.absent k notLength fun i prev => far i (Nat.lt_succ_of_lt prev)

end JsProof.Test262.SmArraySubclass
