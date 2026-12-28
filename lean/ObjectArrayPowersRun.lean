import ObjectArrayPowers

/-!
Two loops share the same Script counter. The first fills a sparse
array. Resetting k and reassigning i between loops preserves the
actual array. Every comparison in the second loop reads an own value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.Powers
open Values

open CountedLoop (value Along Runs Finished Declared)
open TopLevel (Env)
open Assign (indexKey)

structure State where
  table : Object
  k : Nat

inductive Stores (_i : Nat) : State → State → Prop where
  | put : Exact a b j → j < maxLength →
      lengthOf o = some (n,true) → o.own (indexKey j) = none →
      writeElement o n true (indexKey j) (value b) = (true,u) →
      Stores _i ⟨o,a⟩ ⟨u,b⟩

inductive Checks (_i : Nat) : State → State → Prop where
  | read : Exact a b j → j < maxLength →
      o.own (indexKey j) = some (.fresh (value b)) →
      Checks _i ⟨o,a⟩ ⟨o,b⟩

def storeState (proto : Option ObjectId) (i : Nat) : State :=
  ⟨(plan proto).state i,2^i⟩

def checkState (proto : Option ObjectId) (n i : Nat) : State :=
  ⟨(plan proto).state n,2^i⟩

theorem writes (proto : Option ObjectId) {n} (limit : n ≤ 32) :
    Along n Stores (storeState proto) := by
  intro i lt
  have ok := valid proto limit
  obtain ⟨a,b⟩ := ok i lt
  have safe := (ok.prefix (Nat.le_of_lt lt)).built
  exact .put (exact (Nat.lt_of_lt_of_le lt limit)) b safe.length (safe.absent a b) (safe.put a b)

theorem reads (proto : Option ObjectId) {n m} (limit : n ≤ 32) (within : m ≤ n) :
    Along m Checks (checkState proto n) := by
  intro i lt
  have ok := valid proto limit
  have done := Nat.lt_of_lt_of_le lt within
  exact .read (exact (Nat.lt_of_lt_of_le done limit)) (ok i done).2 (ok.built.saved i done).2

def Both (env : Env) (key : Key) (proto : Option ObjectId) (strict : Bool) (n m : Nat) :=
  ∃ beginEnv after start last table,
    Declared env key strict 0 beginEnv ∧
    Runs strict key n Stores 0 beginEnv ⟨build proto 0 [],1⟩ after ⟨table,2^n⟩ ∧
    after.assign (.script strict) key (value 0) = some start ∧
    Runs strict key m Checks 0 start ⟨table,1⟩ last ⟨table,2^m⟩ ∧
    Finished env key strict m last ∧ lengthOf table = some ((plan proto).size n,true)

theorem both {env : Env} {key : Key} (proto : Option ObjectId) (strict : Bool) {n m}
    (limit : n ≤ 32) (within : m ≤ n)
    (missing : TopLevel.find key env.locals = none) (free : env.target.own key = none)
    (openForWrite : env.target.extensible = true) : Both env key proto strict n m := by
  have small := Nat.le_trans limit (by decide : 32 ≤ 2^53)
  obtain ⟨a,b,allocated,steps,done⟩ := (writes proto limit).fresh strict small missing free openForWrite
  have stillMissing : TopLevel.find key b.locals = none := by rw [done.kept.1,missing]
  obtain ⟨c,d,restart,checks,last⟩ :=
    (reads proto limit within).again strict (Nat.le_trans within small) stillMissing done.descriptor
  exact ⟨a,b,c,d,(plan proto).state n,allocated,steps,restart,checks,
    last.before done.kept,(valid proto limit).built.length⟩

end JsProof.Objects.Arrays.Powers
