import Test262IntlPlainNumberRun
import ObjectStringSearch

/-!
A successful indexOf result has a concrete occurrence, a minimal
position and a returned Number distinct from −1. Each subsequent
assertion runs using the existing cache of its formatter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPlainNumber
open Values Objects


open Intl Intl.PlainNumber
open Strings (Search)
open Strings.Occurrence (At)
set_option exponentiation.threshold 4096

def begins (needle string : Text) :=
  decide (Strings.Occurrence.first string needle 0 = some 0)

def Included (needle string : Text) :=
  At string needle 0 ∧ Search.answer string needle .nan .indexOf =
    .number (.ofNat 0) ∧ Search.answer string needle .nan .indexOf ≠ .number (.ofInt (-1))

theorem included {needle string} (ok : begins needle string = true) : Included needle string := by
  have located : Strings.Occurrence.first string needle (Search.clamp string .nan) = some 0 := by
    rw [Search.nan];exact of_decide_eq_true ok
  have first := ((Search.matches_first _).mp located).2.1
  refine ⟨first,?_,?_⟩ <;> rw [Search.answer,located]
  · rfl
  · decide

def find (x y : Literal) : Bool :=
  match compute .usual x,compute .percent y with
  | some first,some second => begins first second
  | _,_ => false

def verify : Program → Bool
  | .signs a b => distinct .usual a && distinct .usual b
  | .percent x y _ z => find x y && distinct .percent z
  | .strings xs => (!xs.isEmpty) && xs.all agrees

def Single (p : Plan) :=
  Construct p 5 10 (initial p .usual) (single p) ∧ CallsOn p 10 11 (single p) (bindAt 10 (single p))

def Paired (x y : Literal) (z : Contrast) :=
  let a := initial .usual .percent
  let b := bindAt 10 both
  let c := bindAt 11 b
  Construct .usual 5 10 a (make .usual a) ∧ Construct .percent 6 11 (make .usual a) both ∧
  CallsOn .usual 10 12 both b ∧ CallsOn .percent 11 13 b c ∧
  Access 10 12 c c ∧ c.heap.extra.captures 12 = some (.number,10) ∧ c.plans 10 = some .usual ∧
  (∃ u v, Output .usual b 12 x u ∧ Output .percent c 13 y v ∧ Included u v) ∧
  Different .percent c 13 z

def Passed : Program → Prop
  | .signs x y => Single .usual ∧ Different .usual (bindAt 10 (single .usual)) 11 x ∧
      Different .usual (bindAt 10 (single .usual)) 11 y
  | .percent x y _ z => Paired x y z
  | .strings xs => Single .precise ∧ xs.isEmpty = false ∧
      ∀ row ∈ xs, Accurate (bindAt 10 (single .precise)) 11 row

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases p with
  | signs a b =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨one _,contrasted (one _).2 l,contrasted (one _).2 r⟩
  | percent x y msg z =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b,c,d,u,v,w⟩ := two
    unfold find at l
    split at l
    next i j fi fj =>
      exact ⟨a,b,c,d,u,v,w,⟨i,j,output c fi,output d fj,included l⟩,contrasted d r⟩
    next => cases l
  | strings xs =>
    obtain ⟨yes,all⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨one _,Bool.not_eq_true' _ |>.mp yes,
      fun row h => accurate (one _).2 ((checked_all _ xs).mp all row h)⟩

end JsProof.Test262.IntlPlainNumber
