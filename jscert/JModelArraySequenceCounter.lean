import JModelArraySequenceMath
import FlowCounterBounds

/-!
Compile the two sparse loop bodies. The same position test is used in
both passes. Storage requires an empty slot and an actual successful
write. Reading the slot leaves the table unchanged.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySequenceVM
open Objects Arrays Flow.Counter
open CountedLoop (value)
open Assign (indexKey)
variable {A S : Type} {s t : S} {i n : Nat} {k : Key} {strict : Bool}
  {e f : TopLevel.Env} {op : Transition S} {code : Body S}

def change (act : S → Option S) : Code S Unit :=
  .read fun x =>
    match act x with
    | some y => .write y (.done ())
    | none => .blocked "invalid array loop operation"

theorem change_iff {act : S → Option S} : Trace (change act) s () t ↔ act s = some t := by
  rw [trace_iff,change,Flow.Runs.read_iff]
  cases act s with
  | none => exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | some u => rw [Flow.Runs.write_iff,Flow.Runs.done_iff,and_iff_right rfl,Option.some.injEq]

theorem body_iff (same : ∀ {j a b}, does code j a b ↔ op j a b) (fit : n ≤ 2^53) :
    Closed strict k n (does code) 0 n e s f t ↔
      CountedLoop.Runs strict k n op 0 e s f t :=
  (closed_congr same).trans (concrete_iff (Nat.zero_le n) fit)

theorem program_relate (same : ∀ {j a b}, does code j a b ↔ op j a b) (fit : n ≤ 2^53) :
    Trace (program strict k n code 0 n) (e,s) () (f,t) ↔
    ∃ d, CountedLoop.Declared e k strict 0 d ∧ CountedLoop.Runs strict k n op 0 d s f t :=
  program_iff.trans (exists_congr fun _ => and_congr Iff.rfl (body_iff same fit))

def next (a : Nat) (act : Nat → Nat → Option A) : Option A :=
  if 2 ≤ a*2 ∧ a*2-2 < maxLength then act (a*2) (a*2-2) else none

theorem next_iff {a : Nat} {act : Nat → Nat → Option A} {r : A} :
    next a act = some r ↔ ∃ b j, Powers.Exact a b j ∧ j < maxLength ∧ act b j = some r := by
  constructor
  · intro ok
    by_cases fit : 2 ≤ a*2 ∧ a*2-2 < maxLength
    · exact ⟨_,_,(double_iff fit.2).mpr ⟨rfl,Nat.sub_add_cancel fit.1⟩,fit.2,
        (ite_eq_left fit).symm.trans ok⟩
    · rw [next,ite_eq_right fit] at ok
      cases ok
  · rintro ⟨b,j,arith,fit,ran⟩
    have allowed := (select a).mp ⟨b,j,arith,fit⟩
    obtain ⟨rfl,eq⟩ := (double_iff fit).mp arith
    rw [next,ite_eq_left allowed,← eq,Nat.add_sub_cancel]
    rw [← eq] at ran
    exact ran

def install (o : Object) (b j : Nat) : Option Powers.State := do
  let some (n,true) := lengthOf o | none
  if o.own (indexKey j) = none then
    let (true,u) := writeElement o n true (indexKey j) (value b) | none
    return ⟨u,b⟩
  else none

theorem install_iff {o : Object} {b j : Nat} {r : Powers.State} :
    install o b j = some r ↔
      ∃ n u, lengthOf o = some (n,true) ∧ o.own (indexKey j) = none ∧
        writeElement o n true (indexKey j) (value b) = (true,u) ∧ r = ⟨u,b⟩ := by
  constructor
  · intro done
    unfold install at done
    cases size : lengthOf o with
    | none => rw [size] at done; cases done
    | some pair =>
      obtain ⟨n,w⟩ := pair
      rw [size] at done
      cases w with
      | false => cases done
      | true =>
        dsimp only at done
        by_cases own : o.own (indexKey j) = none
        · rw [ite_eq_left own] at done
          cases wrote : writeElement o n true (indexKey j) (value b) with
          | mk accepted u =>
            rw [wrote] at done
            cases accepted with
            | false => cases done
            | true => exact ⟨n,u,rfl,own,wrote,(Option.some.inj done).symm⟩
        · rw [ite_eq_right own] at done
          cases done
  · rintro ⟨n,u,size,own,wrote,rfl⟩
    rw [install,size]
    dsimp only
    rw [ite_eq_left own,wrote]
    rfl

def put : Body Powers.State := fun _ => change fun s => next s.k (install s.table)

def check : Body Powers.State := fun _ => change fun s =>
  next s.k fun b j =>
    if s.table.own (indexKey j) = some (.fresh (value b)) then some ⟨s.table,b⟩ else none

variable {x y : Powers.State}

theorem put_iff : does put i x y ↔ Powers.Stores i x y := by
  rw [does,put,change_iff,next_iff]
  constructor
  · rintro ⟨b,j,arith,fit,ran⟩
    obtain ⟨n,u,size,own,wrote,rfl⟩ := install_iff.mp ran
    exact .put arith fit size own wrote
  · intro ran
    cases ran with
    | put arith fit size own wrote =>
      exact ⟨_,_,arith,fit,install_iff.mpr ⟨_,_,size,own,wrote,rfl⟩⟩

theorem check_iff : does check i x y ↔ Powers.Checks i x y := by
  rw [does,check,change_iff,next_iff]
  constructor
  · rintro ⟨b,j,arith,fit,ran⟩
    by_cases own : x.table.own (indexKey j) = some (.fresh (value b))
    · rw [ite_eq_left own] at ran
      cases Option.some.inj ran
      exact .read arith fit own
    · rw [ite_eq_right own] at ran
      cases ran
  · intro ran
    cases ran with
    | read arith fit own => exact ⟨_,_,arith,fit,ite_eq_left own⟩

end JsProof.JSCert.Registered.ArraySequenceVM
