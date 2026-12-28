import Test262LetLineRule
import Test262BlockAbruptSequence

/-!
ECMA-262 edition 16 §§8.2.11 and 14.13.4. Recurse through each label to discover the top-level function. LabelledEvaluation carries the active labels through the chain. As the final declaration evaluates to empty, every label passes that normal completion through.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLabel
open TryFlow (withLabel labelled_iff LabelledAction)
open BlockAbrupt (follow follow_iff)

inductive Item where
  | declaration (name : String)
  | labelled (name : String) (child : Item)

def nest (fn : String) : List String → Item
  | [] => .declaration fn
  | x::xs => .labelled x (nest fn xs)

def top : Item → List String
  | .declaration name => [name]
  | .labelled _ d => top d

theorem hoisted (fn labels) : top (nest fn labels) = [fn] := by
  induction labels with
  | nil => rfl
  | cons x xs ih => exact ih

def absent (name : String) : List String → Bool
  | [] => true
  | y::ys => !decide (name = y) && absent name ys

theorem absent_iff {name labels} : absent name labels = true ↔ name ∉ labels := by
  induction labels with
  | nil => exact ⟨fun _ h => (nomatch h),fun _ => rfl⟩
  | cons x xs ih =>
    rw [absent,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,ih]
    constructor
    · rintro ⟨a,b⟩ mem
      cases mem with
      | head => exact a rfl
      | tail _ m => exact b m
    · exact fun h => ⟨fun e => h (e ▸ List.Mem.head _),fun k => h (.tail _ k)⟩

def unique : List String → Bool
  | [] => true
  | h::t => absent h t && unique t

theorem unique_iff {xs} : unique xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons h t ih => rw [unique,Bool.and_eq_true,absent_iff,ih,List.nodup_cons]

variable {S V : Type}

def evaluate : Item → LabelledAction S V
  | .declaration _ => fun _ s => some (.normal none,s)
  | .labelled name child => withLabel name (evaluate child)

theorem evaluated (d : Item) (labels) (s : S) :
    evaluate (V := V) d labels s = some (.normal none,s) := by
  induction d generalizing labels with
  | declaration _ => rfl
  | labelled x child ih => exact labelled_iff.mpr ⟨_,ih _,.normal⟩

theorem sequenced (first second : Item) (s : S) :
    follow (evaluate first []) (evaluate (V := V) second []) s =
      some (.normal none,s) :=
  follow_iff.mpr (.more (evaluated ..) (evaluated ..))

end JsProof.Test262.AnnexLabel
