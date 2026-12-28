import Test262TemporalDefaultSetup

/-!
For a bound Temporal.Duration, ToTemporalDuration copies the
slots into a fresh instance. Record inputs follow the ordered
Get and conversion trace. Subtraction creates a negated duration
before reading the options.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalTypes (CreatedDuration createDuration negateDuration)
variable {S : Type} {w u t : World S} {r : Realm} {j : ObjectId}
  {sub : Bool} {amt : Amount} {d : Duration}

def Signed (r : Realm) (w : World S) (d : Duration) (sub : Bool) (t : World S) :=
  if sub then ∃ k, CreatedDuration r w (negateDuration d) k t else t = w

theorem make_signed (r : Realm) (w : World S)
    (ok : sub = true → (negateDuration d).valid = true) :
    ∃ t, Signed r w d sub t ∧ w.extendsHeap t := by
  cases sub with
  | false => exact ⟨_,rfl,World.unchanged _⟩
  | true =>
    obtain ⟨k,_,made,e⟩ := createDuration r w (ok rfl)
    exact ⟨_,⟨k,made⟩,e⟩

inductive Converted (r : Realm) (w : World S) (j : ObjectId) (sub : Bool) :
    Amount → Duration → World S → Prop where
  | copy {x d u t k} :
      w.internal j = some (.duration d) →
      CreatedDuration r w d k u → Signed r u d sub t →
      Converted r w j sub (.instanceOf x) d t
  | record {xs t} : TemporalTypes.ToDuration r w xs j sub t →
      Converted r w j sub (.record xs) (TemporalTypes.duration xs) t

theorem convert (slot : Slot r w j (some amt)) (clean : Clean r w)
    (material : Material sub amt d) :
    ∃ t, Converted r w j sub amt d t ∧ w.extendsHeap t := by
  cases material with
  | instanceOf hit neg =>
    have data := slot.value hit
    have valid : d.valid = true := (TemporalConstruct.valid hit).2.2.2
    obtain ⟨_,u,made,wu⟩ := createDuration r w valid
    obtain ⟨_,signed,ut⟩ := make_signed r u neg
    exact ⟨_,.copy data.1 made signed,World.append wu ut⟩
  | record ok =>
    obtain ⟨_,converted,wt⟩ := TemporalTypes.toDuration slot clean ok
    exact ⟨_,.record converted,wt⟩

theorem plus_negated (d : Duration) :
    count true d = count false (negateDuration d) := by
  simp only [count,negateDuration,ite_true,Bool.false_eq_true,ite_false,Int.neg_mul,
    Int.neg_add]

end JsProof.Test262.TemporalDefault
