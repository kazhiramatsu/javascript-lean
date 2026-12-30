import ObjectRegExpRunPlus
import ObjectRegExpCaseClass

/-! A dynamically created + on one literal or on its singleton class
compiles to the same test in iu mode. Inspect the code points actually
available to the matcher. There is no input from a JavaScript engine. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000
namespace JsProof.Objects.RegExpRunPlus
open Values (Text)
open RegExpSimple (Edition fold compiled)
open RegExpUnicode (points units)
open Strings.Iteration (split)
open RegExpCore (Scanned)

def delimit (xs : Text) : Text := 60 :: (xs ++ [62])

def accepts (e : Edition) (c : Nat) := (RegExpSimple.Spec.mk (.literal c) false).accepts e

def pattern (e : Edition) (c : Nat) (xs : Text) :=
  code (compiled (accepts e c) (delimit xs))

structure Matches (e : Edition) (c : Nat) (xs : Text) : Prop where
  same : ∀ u ∈ xs, fold e u = fold e c
  left : fold e 60 ≠ fold e c
  right : fold e 62 ≠ fold e c

theorem accepts_iff : accepts e c u = true ↔ fold e u = fold e c := decide_eq_true_iff

theorem rejects (diff : fold e u ≠ fold e c) : accepts e c u = false :=
  decide_eq_false diff

theorem selection (ok : Matches e c (c :: cs)) :
    Scanned (pattern e c (c :: cs)) 0 (delimit (c :: cs)) (some (hit (c :: cs) 62)) := by
  apply scanned
  · intro u mem
    have index : u ∈ delimit (c :: cs) := .tail 60 (List.mem_append_left [62] mem)
    rw [RegExpSimple.represented _ index]
    exact accepts_iff.mpr (ok.same _ mem)
  · exact RegExpSimple.miss _ (rejects ok.left) _
  · exact RegExpSimple.miss _ (rejects ok.right) _

end JsProof.Objects.RegExpRunPlus
