import Test262TemporalFactoryDefaultsCall

/-!
Create the branded value and the two-element array before the loop. Read length once. A callback receives the actual element read in the current heap. All three calls must complete before the next index.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryDefaults
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live)
open TemporalTypes (Bag Part Atom Clean)
open TemporalDefault (Expect)
open TemporalOverflow (Item Held Backed factoryOK)
open TemporalInlineOptions (Parents)
open Constrain (Form)
open TemporalHelpers (Helper)
variable {S : Type} {w t u z : World S} {f : Family} {i j k func : ObjectId} {v : Payload}
variable {r : Realm} {strict : Bool} {x : Item} {y : V} {b : Bag}
variable {q : Setup} {a : Row} {rows : List Row} {p : Program}
open TemporalBuiltin (Resolved resolved)
open TemporalReplica (Inspected)

open TemporalFactoryOption (Dense)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)

variable {xs : List Item} {ys : List V} {n : Nat}

inductive ForEach (strict : Bool) (q : Setup) (f : Family) (rows : List Row)
    (a n : Nat) : World S → Nat → List Item → World S → Prop where
  | done {w : _} : ForEach strict q f rows a n w n [] w
  | step {w i o x y v u rest t : _} : i < n → w.heap.node a = some o →
    o.own (indexKey i) = some (.data y true true true) →
    Reads w.heap a (indexKey i) y → Sequence strict q f x y v rows w u →
    ForEach strict q f rows a n u (i+1) rest t →
    ForEach strict q f rows a n w i (x::rest) t

theorem visit (strict : Bool) (ctx : Ready q f w)
    (dense : Dense w j n i ys) (held : Backed q.runtime w xs ys)
    (ok : xs.all (test f rows) = true) :
    ∃ t, ForEach strict q f rows j n w i xs t ∧ w.extendsHeap t := by
  induction xs generalizing w i ys with
  | nil =>
    cases held
    have eq : i = n := dense.size
    rw [eq]
    exact ⟨_,.done,World.unchanged _⟩
  | cons x xs ih =>
    cases held with
    | @cons _ y _ tail hy more =>
      obtain ⟨o,node,own⟩ := dense.own 0 y rfl
      have bound : i < n := by
        rw [← dense.size,List.length_cons,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      rw [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨v,valid⟩ := checked ok.1
      obtain ⟨u,body,wu⟩ := sequence strict ctx hy valid
      obtain ⟨_,rest,ext⟩ := ih (ctx.keep wu) (dense.next wu) (more.later wu) ok.2
      exact ⟨_,.step bound node own (IntrinsicOwn.reads node own) body rest,World.append wu ext⟩

def Loop (strict : Bool) (q : Setup) (p : Program) (w t : World S) :=
  ∃ ys u a z,
    Resolved strict w.heap q.temporal.root q.temporal.ctor (.ctor p.input.family.name) ∧
    TemporalOverflow.Evaluate q.runtime w p.items ys u ∧
    TemporalTypes.Literal q.runtime u ys a z ∧
    Reads z.heap a lengthKey (.primitive (.number (.ofNat 2))) ∧
    ForEach strict q p.input.family p.loop a 2 z 0 p.items t

theorem loop (strict : Bool) (ctx : Ready q p.input.family w)
    (support : p.items.all (factoryOK p.input.family) = true)
    (ok : p.items.all (test p.input.family p.loop) = true) :
    ∃ t, Loop strict q p w t ∧ w.extendsHeap t := by
  obtain ⟨ys,u,made,held,size,wu⟩ := TemporalOverflow.evaluate q.runtime w support
  have count : ys.length = 2 := size
  have small : ys.length ≤ Arrays.maxLength := by rw [count]; decide
  obtain ⟨a,z,literal,arr,uz⟩ := TemporalTypes.literal q.runtime u small
  have dense := TemporalFactoryOption.dense literal small
  have length := (arr.2 _ (World.unchanged _)).1
  rw [count] at dense length
  have wz := World.append wu uz
  obtain ⟨t,done,zt⟩ := visit strict (ctx.keep wz) dense (held.later uz) ok
  exact ⟨_,⟨_,_,_,_,resolved _ (.ctor ctx.api.owner),made,literal,length,done⟩,World.append wz zt⟩

end JsProof.Test262.TemporalFactoryDefaults
