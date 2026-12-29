import Test262TypedImmutableSetHeap
import Test262TypedImmutableGatePrepare

/-!
Both view lengths admit exactly two of the candidate indices (zero
and one). HasOwnProperty temporarily converts the raw key and then the
helper restores the log to its previous length. Compute presence from
the actual immutable [[GetOwnProperty]], including the invalid cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayIndex (Classified Snapshot Valid)
open TypedArrayWrite (fromView fromHeap)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open Assign (indexKey)
open TypedImmutableIndex (descriptor)
open TypedArrays.Immutable (World)
open TypedImmutableGate (full Prepared column Converted Built)

structure Target (locked : Protection) (a : Snapshot) : Prop where
  view : a.record.id = 3
  immutable : locked a.record.view.buffer = true
  width : ∃ count, a.record.length = some count ∧ 2 ≤ count ∧ count ≤ 3

variable {locked : Protection} {a : Snapshot} {k : Code} {n : Number} {i : Nat}

theorem Code.small (hit : k.hit = some i) : i < 2 := by
  cases k <;> cases hit <;> decide

theorem Target.indices (t : Target locked a) (same : Code.index n = k.hit) :
    Valid a.record n i ↔ k.hit = some i := by
  obtain ⟨count,size,minimum,maximum⟩ := t.width
  constructor
  · intro v
    obtain ⟨len,found,bound⟩ := v.bound
    have eq := Option.some.inj (size.symm.trans found)
    subst len
    rw [← same,Code.index,ByteConversions.integer_iff.mpr v.exact]
    have short := Nat.lt_of_lt_of_le bound maximum
    exact ite_eq_right (show ¬ (n = .negZero ∨ 3 ≤ i) from
      fun h => Or.elim h v.sign (Nat.not_le_of_lt short))
  · intro hit
    have small := Code.small hit
    rw [hit] at same
    unfold Code.index at same
    cases val : ByteConversions.integer (.number n) with
    | none => rw [val] at same; cases same
    | some z =>
      rw [val] at same
      cases z with
      | negSucc => cases same
      | ofNat j =>
        dsimp only at same
        by_cases bad : n = .negZero ∨ 3 ≤ j
        · rw [ite_eq_left bad] at same; cases same
        rw [ite_eq_right bad] at same
        cases same
        exact ⟨ByteConversions.integer_iff.mp val,fun h => bad (.inl h),
          count,size,Nat.lt_of_lt_of_le small minimum⟩

theorem Target.found (t : Target locked a) (same : Code.index n = k.hit) :
    (descriptor locked a n).isSome = k.hit.isSome := by
  cases seen : k.hit with
  | none =>
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,valid⟩ := TypedImmutableIndex.present_iff.mp yes
    have found := (t.indices same).mp valid
    rw [seen] at found
    cases found
  | some i => exact TypedImmutableIndex.present_iff.mpr ⟨i,(t.indices same).mpr seen⟩

def Probe (locked : Protection) (a : Snapshot) (log : Column) (q : Input)
    (childTest yes : Bool) : Prop :=
  ∃ after desc,
    Turn q.raw log q.code.key after ∧ after.take log.length = log ∧
    (if childTest then ((base after).node 4).map (fun o => o.own q.code.key)
      else TypedImmutableIndex.own locked a (base after) q.code.key) = some desc ∧
    desc.isSome = yes

theorem probe_view (t : Target locked a) {q : Input} (ok : q.accept = true) (log : Column) :
    Probe locked a log q false q.code.hit.isSome := by
  obtain ⟨n,route,same,_⟩ := q.code.classified
  exact ⟨_,descriptor locked a n,Input.key ok log,q.restore log,
    TypedImmutableIndex.own_numeric _ _ _ route,t.found same⟩

theorem probe_child (locked : Protection) (a : Snapshot) {q : Input}
    (ok : q.accept = true) (log : Column) : Probe locked a log q true false := by
  refine ⟨_,none,Input.key ok log,q.restore log,?_,rfl⟩
  exact congrArg some (child_absent q.code .undef .undef)

def Origin (chain : Bool) := if chain then 4 else 3

theorem Target.path (t : Target locked a) (chain : Bool) (log : Column) (q : Input) :
    TypedArrayWrite.Reaches (fromView a) (fromHeap a (base log)) q.code.key 2 (Origin chain) := by
  have eq : (fromView a).id = 3 := t.view
  cases chain with
  | false => change TypedArrayWrite.Reaches _ _ _ 2 3;rw [← eq];exact .here
  | true =>
    apply TypedArrayWrite.Reaches.miss (o:=child .undef .undef) (parent:=3) _
      rfl (child_absent ..) rfl
    · rw [← eq];exact .here
    · rw [eq];decide
end JsProof.Test262.TypedImmutableSet
