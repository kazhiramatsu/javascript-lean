import Test262TemporalOverflowOptions

/-!
Evaluation precedes construction of the array and lookup of the method.
Retain the exact value stored at each array index so that later iterations
cannot substitute an unrelated input of the same Temporal type.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflow
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input)
open TemporalTypes (Bag Access)
open TemporalDefault (Amount Slot Allocated)
open Values (Number Text)

variable {S : Type} {r : Realm} {w u v t : World S} {i j : ObjectId} {s : Site} {x : Text}

variable {f : Family} {e : Item} {y : Objects.Value} {items : List Item} {vs : List Objects.Value}

inductive Made (r : Realm) (w : World S) : Item → Objects.Value → World S → Prop where
  | construct {input j t : _} :
      Allocated r w (some (.instanceOf input)) j t → Made r w (.temporal input) (.object j) t
  | record {xs j t : _} :
      Allocated r w (some (.record xs)) j t → Made r w (.fields xs) (.object j) t
  | text {x : Text} : Made r w (.text x) (.primitive (.text x)) w

inductive Held (r : Realm) (w : World S) : Item → Objects.Value → Prop where
  | construct {input j : _} : Slot r w j (some (.instanceOf input)) →
      Held r w (.temporal input) (.object j)
  | record {xs j : _} : Stored r xs j w → Held r w (.fields xs) (.object j)
  | text {x : Text} : Held r w (.text x) (.primitive (.text x))

theorem Held.later (h : Held r w e y) (ext : w.extendsHeap t) : Held r t e y := by
  cases h with
  | construct slot => exact .construct (slot.later ext)
  | record stored => exact .record (stored.preserved ext)
  | text => exact .text

theorem make (r : Realm) (w : World S) (valid : factoryOK f e = true) :
    ∃ y t, Made r w e y t ∧ Held r t e y ∧ w.extendsHeap t := by
  cases e with
  | temporal input =>
    rw [factoryOK,Bool.and_eq_true] at valid
    obtain ⟨_,_,made,slot,ext⟩ := TemporalDefault.allocate r w
      (m := some (.instanceOf input)) valid.2
    exact ⟨_,_,.construct made,.construct slot,ext⟩
  | fields xs =>
    obtain ⟨_,_,made,slot,ext⟩ := TemporalDefault.allocate r w (m := some (.record xs)) rfl
    exact ⟨_,_,.record made,.record slot,ext⟩
  | text x => exact ⟨_,_,.text,.text,World.unchanged _⟩

inductive Evaluate (r : Realm) : World S → List Item → List Objects.Value → World S → Prop where
  | nil {w : World S} : Evaluate r w [] [] w
  | cons {w e y u items vs t : _} : Made r w e y u → Evaluate r u items vs t → Evaluate r w (e::items) (y::vs) t

inductive Backed (r : Realm) (w : World S) : List Item → List Objects.Value → Prop where
  | nil : Backed r w [] []
  | cons {e y items vs : _} : Held r w e y → Backed r w items vs → Backed r w (e::items) (y::vs)

theorem Backed.later (h : Backed r w items vs) (ext : w.extendsHeap t) :
    Backed r t items vs := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.later ext) ih

theorem evaluate (r : Realm) (w : World S) (ok : items.all (factoryOK f) = true) :
    ∃ vs t, Evaluate r w items vs t ∧ Backed r t items vs ∧
      vs.length = items.length ∧ w.extendsHeap t := by
  induction items generalizing w with
  | nil => exact ⟨_,_,.nil,.nil,rfl,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,_,made,held,wu⟩ := make r w ok.1
    obtain ⟨_,_,rest,backed,len,ut⟩ := ih _ ok.2
    exact ⟨_,_,.cons made rest,.cons (held.later ut) backed,
      congrArg Nat.succ len,World.append wu ut⟩

end JsProof.Test262.TemporalOverflow
