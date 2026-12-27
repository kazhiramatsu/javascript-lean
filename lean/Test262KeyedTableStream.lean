import Test262KeyedTableInput

/-!
Only a dense literal in a pristine Realm enters the iterable branch.
Its iterator reads the same immutable array on every advance. Neither
the built-in adder nor these data property reads can modify the heap.
Consequently a single checked length and the sequence of indexed Gets
suffice for the normal path. Rejection proves nothing about IteratorClose.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

def adder (b : Brand) : Method := if b.paired then .set else .add

def verifyRead (h : World) (i : ObjectId) (k : Key) (expected : V) : Option Unit := do
  let v ← ObjectBox.read h i k
  guard (decide (v = expected))

def stream (h : World) (id : ObjectId) (start : Nat) : Nat → Option (List V)
  | 0 => some []
  | n+1 => do
    let v ← ObjectBox.read h id (Assign.indexKey start)
    let vs ← stream h id (start+1) n
    return v::vs

inductive Reads (h : World) (id : ObjectId) : Nat → Nat → List V → Prop
  | exhausted : Reads h id i 0 []
  | take : ClassBoxed.Data h id (Assign.indexKey i) v →
      Reads h id (i+1) n vs → Reads h id i (n+1) (v::vs)

def fill (s : State) (b : Brand) (self : ObjectId) : Source → Option Keyed.Table
  | .omit | .nullish _ => some []
  | .iterable id n => do
    verifyRead s.heap self (key (adder b).label) (.object (fn b (adder b)))
    verifyRead s.heap id Assign.lengthKey (.primitive (.number (.ofNat n)))
    let vs ← stream s.heap id 0 n
    Keyed.consume (ObjectBox.read s.heap) s.reg b self [] vs

def Filled (s : State) (b : Brand) (self : ObjectId) (xs : Keyed.Table) : Source → Prop
  | .omit | .nullish _ => xs = []
  | .iterable id n =>
    ClassBoxed.Data s.heap self (key (adder b).label) (.object (fn b (adder b))) ∧
    ClassBoxed.Data s.heap id Assign.lengthKey (.primitive (.number (.ofNat n))) ∧
    ∃ vs, Reads s.heap id 0 n vs ∧
      Keyed.Consumes (ObjectBox.read s.heap) s.reg b self [] vs xs

variable {h : World} {s : State} {b : Brand} {id i n self : Nat} {k : Key}
  {v : V} {vs : List V} {xs : Keyed.Table} {src : Source}

theorem verify_iff : verifyRead h id k v = some () ↔ ClassBoxed.Data h id k v := by
  rw [← ClassBoxed.data_iff]
  constructor
  · intro ok
    obtain ⟨_,found,ok⟩ := unpack ok
    cases of_decide_eq_true (guarded ok)
    exact found
  · intro ok
    exact repack ok (by rw [decide_eq_true rfl]; rfl)

theorem stream_iff : stream h id i n = some vs ↔ Reads h id i n vs := by
  constructor
  · intro ok
    induction n generalizing i vs with
    | zero => cases ok; exact .exhausted
    | succ _ ih =>
      obtain ⟨_,found,ok⟩ := unpack ok
      obtain ⟨_,tail,done⟩ := unpack ok
      cases done
      exact .take (ClassBoxed.data_iff.mp found) (ih tail)
  · intro ok
    induction ok with
    | exhausted => rfl
    | take read _ more => exact repack read.1 (repack more rfl)

theorem Reads.count (ok : Reads h id i n vs) : vs.length = n := by
  induction ok with
  | exhausted => rfl
  | take _ _ ih => exact congrArg Nat.succ ih

theorem fill_iff : fill s b self src = some xs ↔ Filled s b self xs src := by
  cases src with
  | iterable id n =>
    constructor
    · intro ok
      obtain ⟨_,add,ok⟩ := unpack ok
      obtain ⟨_,length,ok⟩ := unpack ok
      obtain ⟨_,read,ok⟩ := unpack ok
      exact ⟨verify_iff.mp add,verify_iff.mp length,_,stream_iff.mp read,Keyed.consume_iff.mp ok⟩
    · rintro ⟨add,length,_,read,ok⟩
      exact repack (verify_iff.mpr add) (repack (verify_iff.mpr length)
        (repack (stream_iff.mpr read) (Keyed.consume_iff.mpr ok)))
  | _ => constructor <;> intro eq <;> cases eq <;> rfl

theorem Filled.valid (ok : Filled s b self xs src) : Keyed.Valid s.reg b xs := by
  cases src with
  | iterable id n =>
    obtain ⟨_,_,_,_,built⟩ := ok
    exact built.preserves (Keyed.empty_valid _ _)
  | _ => cases ok;exact Keyed.empty_valid _ _

theorem Filled.bound (ok : Filled s b self xs (.iterable id n)) : Keyed.size xs ≤ n := by
  obtain ⟨_,_,_,read,built⟩ := ok
  have le := built.size_le
  change Keyed.size xs ≤ 0 + _ at le
  rw [Nat.zero_add,read.count] at le
  exact le

theorem entry_gets {e : Keyed.Entry} (paired : b.paired = true)
    (ok : Keyed.EntryOf (ObjectBox.read h) b v e) :
    ∃ j, v = .object j ∧
      ClassBoxed.Data h j (Assign.indexKey 0) e.key ∧
      ClassBoxed.Data h j (Assign.indexKey 1) e.value := by
  cases ok with
  | single no => rw [no] at paired; cases paired
  | pair _ fst snd => exact ⟨_,rfl,ClassBoxed.data_iff.mp fst,ClassBoxed.data_iff.mp snd⟩
end JsProof.Test262.KeyedTable
