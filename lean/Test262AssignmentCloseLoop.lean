import Test262AssignmentCloseFailure

/-!
Materialize all array terms before the first invocation. Every for-of
step reads the current length and slot from the actual heap. The final
done check is an independent premise.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment
open CompoundAccess (require_eq)

def Term.evaluate (h : World) : Term → V × World
  | .primitive d => (.primitive d,h)
  | .symbol => ObjectBox.freshSymbol h
  | .object => ObjectBox.literalObject h []

def values (h : World) : List Term → List V × World
  | [] => ([],h)
  | item::tail =>
    let (v,t) := item.evaluate h
    let (xs,u) := values t tail
    (v::xs,u)

def array (h : World) (items : List Term) : Option (ObjectId × World) := do
  let (xs,t) := values h items
  let (.object i,u) ← ObjectBox.literalArray t xs | none
  return (i,u)

def lengthAt (h : World) (i n : Nat) : Option Unit := do
  let v ← ObjectBox.read h i Assign.lengthKey
  guard (decide (v = num n))

theorem length_iff {h : World} {i n : Nat} :
    lengthAt h i n = some () ↔ ObjectBox.read h i Assign.lengthKey = some (num n) := by
  unfold lengthAt
  constructor
  · intro ok
    obtain ⟨_,read,hit⟩ := unpack ok
    rw [of_decide_eq_true (guarded hit)] at read
    exact read
  · intro read;exact repack read (require_eq rfl)

def loop (strict : Bool) (f : Frame) (a : ObjectId) :
    Nat → Nat → World → Option World
  | 0,k,h => do
    lengthAt h a k
    return h
  | left+1,k,h => do
    lengthAt h a (k+(left+1))
    let v ← ObjectBox.read h a (Assign.indexKey k)
    let t ← trial strict f h (.invalid v)
    loop strict f a left (k+1) t

inductive Reached (strict : Bool) (f : Frame) (a : ObjectId) :
    Nat → Nat → World → World → Prop where
  | done : ObjectBox.read h a Assign.lengthKey = some (num k) → Reached strict f a 0 k h h
  | step : ObjectBox.read h a Assign.lengthKey = some (num (k+(left+1))) →
      ObjectBox.read h a (Assign.indexKey k) = some v → Trial strict f h (.invalid v) t →
      Reached strict f a left (k+1) t z → Reached strict f a (left+1) k h z

theorem loop_iff {strict : Bool} {f : Frame} {a : ObjectId} {n k : Nat} {h z : World} :
    loop strict f a n k h = some z ↔ Reached strict f a n k h z := by
  constructor
  · intro ok
    induction n generalizing k h with
    | zero =>
      rw [loop] at ok
      obtain ⟨⟨⟩,length_,done⟩ := unpack ok
      cases done
      exact .done (length_iff.mp length_)
    | succ left ih =>
      rw [loop] at ok
      obtain ⟨⟨⟩,length_,ok⟩ := unpack ok
      obtain ⟨_,read,ok⟩ := unpack ok
      obtain ⟨_,ran,tail⟩ := unpack ok
      exact .step (length_iff.mp length_) read (trial_iff.mp ran) (ih tail)
  · intro reached
    induction reached with
    | done len => rw [loop]; exact repack (length_iff.mpr len) rfl
    | step len read ran _ ih =>
      rw [loop]
      exact repack (length_iff.mpr len) (repack read (repack (trial_iff.mpr ran) ih))
end JsProof.Test262.AssignmentClose
