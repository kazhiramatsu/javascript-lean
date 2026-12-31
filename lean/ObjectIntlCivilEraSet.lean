import ObjectKeyedMethods
import ObjectIntlNumberSpanArrays

/-!
Set construction on strings uses SameValueZero, hence the same
collision test as string equality. The final size is invariant under
any injective relabelling, independent of its actual spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CivilEra
open Values (Text)
open NumberSpan (textValue)

def keep (x : Text) : List Text → List Text
  | [] => [x]
  | a::xs => if a = x then a::xs else a::keep x xs

def collect (acc : List Text) : List Text → List Text
  | [] => acc
  | x::xs => collect (keep x acc) xs

def table : List Text → Keyed.Table
  | [] => []
  | t::ts => some ⟨textValue t,textValue t⟩ :: table ts

theorem inserted (x a) :
    Keyed.write (textValue x) (textValue x) (table a) = table (keep x a) := by
  induction a with
  | nil => rfl
  | cons k xs ih =>
    by_cases eq : k = x
    · subst k; rw [table,Keyed.write,ite_eq_left rfl,keep,ite_eq_left rfl,table]
    · have diff : textValue k ≠ textValue x := by
        intro same
        exact eq (Values.Datum.text.inj (Value.primitive.inj same))
      rw [table,Keyed.write,keep,ite_eq_right eq,ite_eq_right diff,ih,table]

theorem size (a) : Keyed.size (table a) = a.length := by
  induction a with
  | nil => rfl
  | cons k xs ih => rw [table,Keyed.size,ih,List.length_cons]

inductive Construct (id : ObjectId) (reg : Keyed.Registered) :
    Keyed.Table → List Text → Nat → Prop
  | done : Keyed.Executes reg .set id t .size
      ⟨.normal (.primitive (.number (.ofNat n))),t⟩ → Construct id reg t [] n
  | add : Keyed.Executes reg .set id t (.store (textValue x) .undef)
      ⟨.normal (.object id),u⟩ → Construct id reg u xs n →
      Construct id reg t (x::xs) n

theorem formed (id reg a xs) :
    Construct id reg (table a) xs (collect a xs).length := by
  induction xs generalizing a with
  | nil =>
    refine .done (Keyed.run_iff.mp ?_)
    rw [Keyed.run,size]
    rfl
  | cons x xs ih =>
    refine .add (u:=table (keep x a)) (Keyed.run_iff.mp ?_) (ih _)
    rw [←inserted];rfl

structure Distinct (render : Text → Text) : Prop where
  visible : ∀ x, render x ≠ []
  injective : ∀ a b, render a = render b → a = b

theorem preserve {f} (valid : Distinct f) (x xs) :
    keep (f x) (xs.map f) = (keep x xs).map f := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,keep,keep]
    by_cases eq : y = x
    · rw [eq,ite_eq_left rfl,ite_eq_left rfl,List.map_cons]
    · have ne : f y ≠ f x := fun same => eq (valid.injective y x same)
      rw [ite_eq_right ne,ite_eq_right eq,List.map_cons,ih]

theorem relabel {f} (valid : Distinct f) (a xs) :
    collect (a.map f) (xs.map f) = (collect a xs).map f := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,collect,collect,preserve valid,ih]

theorem cardinality {f} (valid : Distinct f) (id reg xs) :
    Construct id reg [] (xs.map f) (collect [] xs).length := by
  have built := formed id reg ([].map f) (xs.map f)
  rw [relabel valid,List.length_map] at built
  exact built

end JsProof.Objects.Intl.CivilEra
