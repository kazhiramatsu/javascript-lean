import JModelArraySequenceCounter
import FlowClassOrdinaryLookup

/-!
Observe the same sparse array across declaration, filling, counter
reset and readback. Uniqueness of execution makes its identity concrete
at every possible handoff, including the largest array index.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySequenceVM
open Objects Arrays Flow.Counter
open Test262.ArraySequence (counter start SparseChecks)
open Test262.ArrayOf (initial)
open Test262.IteratorBuild.Id (arrayProto)
open CountedLoop (value Finished)
open Assign (indexKey)
variable {strict : Bool} {n m i : Nat} {table : Object} {after : TopLevel.Env}

def seed : Powers.State := ⟨build (some arrayProto) 0 [],1⟩

def Filled (strict : Bool) (n : Nat) (table : Object) (after : TopLevel.Env) :=
  Trace (program strict counter n put 0 n) (start,seed) () (after,⟨table,2^n⟩)

def Both (strict : Bool) (n m : Nat) (table : Object) :=
  ∃ after fresh last, Filled strict n table after ∧
    Trace (edit fun e => e.assign (.script strict) counter (value 0)) after () fresh ∧
    Trace (loop strict counter m check 0 m) (fresh,⟨table,1⟩) () (last,⟨table,2^m⟩) ∧
    Finished start counter strict m last ∧
    lengthOf table = some ((Powers.plan (some arrayProto)).size n,true)

theorem both_iff (small : n ≤ 2^53) (fits : m ≤ 2^53) :
    (∃ table, Both strict n m table) ↔ Powers.Both start counter (some arrayProto) strict n m := by
  constructor
  · rintro ⟨o,f,g,l,w,reset,r,done,size⟩
    obtain ⟨a,decl,stores⟩ := (program_relate put_iff small).mp w
    exact ⟨a,f,g,l,o,decl,stores,edit_iff.mp reset,
      (body_iff check_iff fits).mp (loop_iff.mp r),done,size⟩
  · rintro ⟨a,f,g,l,o,decl,stores,reset,reads,done,size⟩
    exact ⟨o,f,g,l,(program_relate put_iff small).mpr ⟨a,decl,stores⟩,edit_iff.mpr reset,
      loop_iff.mpr ((body_iff check_iff fits).mpr reads),done,size⟩

def SparsePass (n m : Nat) :=
  (∀ i, i < maxLength →
    Trace (Flow.OrdinaryAccess.lookup arrayProto (indexKey i) 2) initial none initial) ∧
  ∀ strict, ∃ table, Both strict n m table

theorem sparse_iff (small : n ≤ 32) (read : m ≤ n) : SparsePass n m ↔ SparseChecks n m := by
  have bound := Nat.le_trans small (by decide : 32 ≤ 2^53)
  refine and_congr (forall_congr' fun i => forall_congr' fun _ => ?_)
    (forall_congr' fun _ => both_iff bound (Nat.le_trans read bound))
  rw [trace_iff,Flow.OrdinaryAccess.unchanged,and_iff_left rfl,Objects.search_iff]

theorem canonical (ran : Filled strict n table after) (small : n ≤ 32) :
    table = (Powers.plan (some arrayProto)).state n := by
  have bound := Nat.le_trans small (by decide : 32 ≤ 2^53)
  obtain ⟨a,b,decl,steps,_⟩ :=
    (Powers.writes (some arrayProto) small).fresh strict bound (env:=start) (key:=counter)
      rfl rfl rfl
  have other : Filled strict n ((Powers.plan (some arrayProto)).state n) b :=
    (program_relate put_iff bound).mpr ⟨a,decl,steps⟩
  exact congrArg (fun p : TopLevel.Env × Powers.State => p.2.table) (unique ran other).2

theorem saved (ran : Both strict n m table) (small : n ≤ 32) (early : i < n) :
    table.own (indexKey (2^(i+1)-2)) = some (.fresh (value (2^(i+1)))) := by
  obtain ⟨_,_,_,w,_⟩ := ran
  rw [canonical w small]
  exact ((Powers.valid (some arrayProto) small).built.saved i early).2

theorem last_index (ran : Both strict 32 m table) :
    lengthOf table = some (maxLength,true) ∧
    table.own (indexKey (maxLength-1)) = some (.fresh (value (2^32))) ∧
    ¬ ∃ y, does put 32 ⟨table,2^32⟩ y := by
  obtain ⟨_,_,_,w,_⟩ := ran
  rw [canonical w (Nat.le_refl 32)]
  have full := Powers.at_limit (some arrayProto)
  refine ⟨full.1,full.2.1,?_⟩
  rintro ⟨_,extra⟩
  obtain ⟨b,j,arith,fit,_⟩ := next_iff.mp (change_iff.mp extra)
  exact (by decide : ¬ (2 ≤ 2^32*2 ∧ 2^32*2-2 < maxLength))
    ((select _).mp ⟨b,j,arith,fit⟩)

end JsProof.JSCert.Registered.ArraySequenceVM
