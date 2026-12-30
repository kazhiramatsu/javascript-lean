import ObjectIntlCanonicalChange

/-!
Every pair handled by the canonicalizer can exercise the same
effect. In particular a write whose value canonicalizes to the first
tag is visited but omitted from the output as a duplicate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical.Change
open Values (Text)
open Locales (text)
open Assign (lengthKey)
variable {a b aa bb : Text} {out : Tags}

theorem traversed (x : canonical a = some aa) (y : canonical b = some bb) :
    Traversed (options a b) 3 initial (.normal (add (add [] aa) bb),final b) := by
  have len : (options a b).indexed.get initial 3 lengthKey =
      some (.normal (ArrayCallback.indexValue 2),first) := rfl
  have left : Checks (options a b) 3 0 [] first (.normal (add [] aa),next b) := by
    refine .normal (a:=true) (t:=Effect.log first (.has 0)) rfl ?_
    change Gets (options a b) 3 0 [] (Effect.log first (.has 0)) _
    exact .normal (a:=.object 4) (t:=before) rfl (.normal (converts x) (.addTag x (accepted x)))
  have right : Checks (options a b) 3 1 (add [] aa) (next b)
      (.normal (add (add [] aa) bb),final b) := by
    have writes := mutation a b
    refine .normal writes.present ?_
    change Gets (options a b) 3 1 (add [] aa) (found b) _
    exact .normal writes.second (.normal (Canonical.primitive _ y) (.addTag y (accepted y)))
  apply Effect.two len
  rw [Visited]
  refine .normal left ?_
  rw [Visited]
  exact .normal right rfl

structure Effectful (a b : Text) (out : Tags) : Prop where
  action : Mutation a b
  order : Selected [] [a,b] out
  trace : Traversed (options a b) 3 initial (.normal out,final b)
  returned : Created 1 (final b) out
  calls : ∀ self, run (options a b) initial self (.object 3) = some (normal 1 (final b) out)

theorem effectful (proposed : collect [] [a,b] = some out) (size : out.length ≤ Arrays.maxLength) :
    Effectful a b out := by
  have path : Traversed (options a b) 3 initial (.normal out,final b) := by
    rw [collect] at proposed
    cases x : canonical a with
    | none => rw [x] at proposed; cases proposed
    | some aa =>
      rw [x] at proposed
      change collect (add [] aa) [b] = some out at proposed
      rw [collect] at proposed
      cases y : canonical b with
      | none => rw [y] at proposed; cases proposed
      | some bb =>
        rw [y] at proposed
        cases proposed
        exact traversed x y
  have input : collectInput (options a b) initial (.object 3) = some (.normal out,final b) :=
    scan_iff.mpr path
  have made := success input size
  exact ⟨mutation a b,selected proposed,path,made.1,made.2⟩

end JsProof.Objects.Intl.Canonical.Change
