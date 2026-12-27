import Test262ClassArrayPush

/-!
The pinned assert.compareArray reads the two lengths, then compares
indexed values using SameValue. The expected array is a separate literal.
The reads in this profile admit only data paths, so no effect can
invalidate length between iterations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassArray
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assign (indexKey lengthKey)

def matchAt (h : World) (i j : ObjectId) (k : Key) (v : V) : Option Unit := do
  let expected ← ObjectBox.read h j k
  guard (decide (expected = v))
  let actual ← ObjectBox.read h i k
  guard (decide (actual = expected))

def Matched (h : World) (i j : ObjectId) (k : Key) (v : V) :=
  Data h j k v ∧ Data h i k v

def compareAt (h : World) (i j : ObjectId) (n : Nat) : List V → Option Unit
  | [] => some ()
  | v::vs => do
    matchAt h i j (indexKey n) v
    compareAt h i j (n+1) vs

inductive ComparedAt (h : World) (i j : ObjectId) : Nat → List V → Prop where
  | nil : ComparedAt h i j n []
  | cons : Matched h i j (indexKey n) v → ComparedAt h i j (n+1) vs →
      ComparedAt h i j n (v::vs)

def compare (h : World) (x : String) (vs : List V) : Option World := do
  let .object i ← ObjectBox.lookup h x | none
  let o ← Arrays.literal (some Brand.array.prototype) (vs.map some)
  let (j,t) := h.allocate o
  matchAt t i j lengthKey (num vs.length)
  compareAt t i j 0 vs
  return t

def Compared (h : World) (x : String) (vs : List V) (t : World) :=
  ∃ i j o, ObjectBox.lookup h x = some (.object i) ∧
    Arrays.literal (some Brand.array.prototype) (vs.map some) = some o ∧
    h.allocate o = (j,t) ∧ Matched t i j lengthKey (num vs.length) ∧ ComparedAt t i j 0 vs

variable {h t : World} {i j n : ObjectId} {k : Key} {v : V} {vs : List V} {x : String}

theorem match_iff : matchAt h i j k v = some () ↔ Matched h i j k v := by
  constructor
  · intro ok
    obtain ⟨_,expected,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,actual,test⟩ := unpack ok
    rw [of_decide_eq_true (guarded test)] at actual
    rw [of_decide_eq_true (guarded same)] at expected actual
    exact ⟨data_iff.mp expected,data_iff.mp actual⟩
  · rintro ⟨expected,actual⟩
    exact repack expected.1 (repack (x := ()) (by rw [decide_eq_true rfl];rfl)
      (repack actual.1 (by rw [decide_eq_true rfl];rfl)))

theorem compare_at_iff : compareAt h i j n vs = some () ↔ ComparedAt h i j n vs := by
  constructor
  · intro ok
    induction vs generalizing n with
    | nil => exact .nil
    | cons _ _ ih =>
      obtain ⟨a,seen,rest⟩ := unpack ok
      cases a
      exact .cons (match_iff.mp seen) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ rest => exact repack (match_iff.mpr first) rest

theorem compare_iff : compare h x vs = some t ↔ Compared h x vs t := by
  constructor
  · intro ok
    obtain ⟨v,source,ok⟩ := unpack ok
    cases v with
    | object i =>
      obtain ⟨_,made,ok⟩ := unpack ok
      obtain ⟨a,length,ok⟩ := unpack ok
      obtain ⟨b,entries,done⟩ := unpack ok
      cases a
      cases b
      cases done
      exact ⟨_,_,_,source,made,rfl,match_iff.mp length,compare_at_iff.mp entries⟩
    | _ => cases ok
  · rintro ⟨_,_,_,ref,literal,alloc,length,entries⟩
    cases alloc
    exact repack ref (repack literal
      (repack (match_iff.mpr length) (repack (compare_at_iff.mpr entries) rfl)))
end JsProof.Test262.ClassArray
