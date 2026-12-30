import ObjectIntlCaseDotted
import Test262IntlCase

/-!
The expected side of each assertion runs the default transform
independently on the original scalar. Prove both calls agree by
context transport, including the representation bounds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCaseDotted
open Values Objects


open Strings.SpecialCase
open Strings.SpecialCase.Dot
open Strings.Casing (decode)
open IntlCase (Trial Answer)

def defaultCase (s : Text) := transform .undetermined .upper s
def base (s : Text) : Trial := ⟨s,.upper,.undetermined,defaultCase s⟩
def actual (s : Text) (g : Gap) : Trial :=
  ⟨s ++ g.suffix,.upper,.lithuanian,defaultCase s ++ g.between⟩

def fits (s : Text) (x : Nat) (g : Gap) :=
  Strings.allowed (s ++ g.suffix) &&
    decide (decode (s ++ g.suffix) = x::(g.marks ++ [0x307])) &&
    decide ((defaultCase s ++ g.between).length ≤ 9007199254740991)

def matchPoint (s : Text) := match decode s with
  | [x] => soft x && IntlCase.acceptable (base s) && opportunities.all (fits s x)
  | _ => false

structure PointProof (s : Text) (x : Nat) : Prop where
  read : decode s = [x]
  softDotted : soft x = true
  rerun : Answer (base s)
  compare : ∀ g, Answer (actual s g)

theorem pointProof {s : Text} {x : Nat} (atPoint : decode s = [x]) (ok : matchPoint s = true) :
    PointProof s x := by
  rw [matchPoint,atPoint] at ok
  change (soft x && IntlCase.acceptable (base s) && opportunities.all (fits s x)) = true at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Values.checked_all] at ok
  refine ⟨atPoint,ok.1.1,IntlCase.answer ok.1.2,fun g => IntlCase.answer ?_⟩
  have good := ok.2 g g.member
  rw [fits,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at good
  have same := transformed atPoint ok.1.1 g.keeps good.1.2
  change verify .lithuanian .upper (s ++ g.suffix) (defaultCase s ++ g.between) = true
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨⟨good.1.1,transform_iff.mpr same⟩,good.2⟩

end JsProof.Test262.IntlCaseDotted
