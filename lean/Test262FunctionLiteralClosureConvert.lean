import Test262FunctionLiteralClosureTag

/-! Reconstruct the exact call order from independently checked ordinary descriptors and the tag calculation. After successful conversion, adding a string appends UTF-16 code units. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)

def Converted (h u : Store) (i : ObjectId) (s : Text) :=
  Normal h i ∧ Tagging.Describes tagging h (.object i) (.normal (.primitive (.text s)),u) ∧
  Conversion.Exotic.Converts convert sym h none (.object i) (.normal (.primitive (.text s)),u)

theorem converted {h i s u} (plain : Normal h i)
    (ok : Tagging.run tagging h (.object i) = some (.normal (.primitive (.text s)),u)) :
    Converted h u i s := by
  refine ⟨plain,Tagging.sound ok,?_⟩
  apply Conversion.Exotic.FromObject.fallback (method:=.undef) (t:=h) (get_iff.mp plain.1) rfl
  have first : Conversion.Attempts convert h i Conversion.valueOfKey (.normal none,h) :=
    .called (v:=.object 2) (t:=h) (out:=(.normal (.object i),h))
      (get_iff.mp plain.2.1) rfl rfl
  exact Conversion.Ordinary.fallback first
    (.called (v:=.object 3) (t:=h) (out:=(.normal (.primitive (.text s)),u))
      (get_iff.mp plain.2.2) rfl ok)

def append (h : Store) (i : ObjectId) (rhs : Text) : Option (Text × Store) := do
  guard (unaltered h i)
  let (.normal (.primitive (.text s)),u) ← Tagging.run tagging h (.object i) | none
  guard (decide (s.length + rhs.length ≤ 9007199254740991))
  return (s ++ rhs,u)

def Appended (h : Store) (i : ObjectId) (rhs : Text) (v : Text) (u : Store) :=
  ∃ s, Converted h u i s ∧ s.length + rhs.length ≤ 9007199254740991 ∧ v = s ++ rhs

theorem appended {h i rhs v u} (ok : append h i rhs = some (v,u)) : Appended h i rhs v u := by
  unfold append at ok
  obtain ⟨_,a,r⟩ := unpack ok
  obtain ⟨⟨c,t⟩,b,r⟩ := unpack r
  cases c with
  | normal w =>
    cases w with
    | primitive d =>
      cases d with
      | text s =>
        obtain ⟨_,e,r⟩ := unpack r
        cases r
        exact ⟨s,converted (normal (GeneratorMeta.guarded a)) b,
          of_decide_eq_true (GeneratorMeta.guarded e),rfl⟩
      | _ => cases r
    | _ => cases r
  | _ => cases r

end JsProof.Test262.FunctionLiteralClosure
