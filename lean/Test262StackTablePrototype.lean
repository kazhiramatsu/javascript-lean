import Test262StackTableCreate
import Test262StackAccessObserve

/-!
Compute the skip condition by intrinsic identity. Every other prototype has its own constructor, inherits the stack accessor from Error.prototype, yet has no own stack property before and after its helper check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackTable
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

open StackAccess (setStack)

open StackGuard (Hooks distinct_home)
open ErrorCause (trial distinct)

open StackData (Spec One Parents Round trip)
open ErrorIdentity (kinds)
open StackNative (Born born Args atPrototype)

def first := Target.here.ctor (.basic .error)
def next (k : K) := Target.here.ctor k ≠ first

theorem different (k : K) :
    next k ↔ k ≠ .basic .error := by
  cases k with
  | basic f => cases f <;> unfold next <;> decide
  | _ => unfold next; decide

theorem inherited (k : K) (includeRow : next k) :
    start.node (atPrototype k) = some (Target.here.prototypeObject k) ∧
    (Target.here.prototypeObject k).prototype = some home ∧ home ≠ atPrototype k ∧
    0 ≠ atPrototype k := by
  have other := (different k).mp includeRow
  cases k with
  | basic f =>
    cases f
    · exact False.elim (other rfl)
    all_goals exact ⟨rfl,rfl,by decide,by decide⟩
  | _ => exact ⟨rfl,rfl,by decide,by decide⟩

inductive Select : List K → List Row → Prop where
  | done : Select [] []
  | skip : Target.here.ctor k = first → Select ks rows → Select (k::ks) rows
  | push : next k → Get unused start (Target.here.ctor k) prototypeKey
      (.object (Target.here.ctor k)) 1 (.normal (.object (atPrototype k)),start) →
      Select ks rows → Select (k::ks) (prototype k::rows)

def selected : List K → List Row
  | [] => []
  | k::ks => if Target.here.ctor k = first then selected ks else prototype k::selected ks

theorem selects (ks : List K) : Select ks (selected ks) := by
  induction ks with
  | nil => exact .done
  | cons k ks ih =>
    rw [selected]
    split
    next home => exact .skip home ih
    next ne => exact .push ne (StackNative.corePrototypes initial k).1 ih

theorem toRow (included : next k) (accept : Agrees x) : Verified start x (prototype k) := by
  obtain ⟨node,above,away,ne⟩ := inherited k included
  have path : Parents start (atPrototype k) (Target.here.prototypeObject k).prototype := by
    rw [above];exact StackData.up initial away ne
  exact verify accept (trip node away rfl rfl path _)

theorem Select.visits (ok : Select ks rows) (accept : Agrees x) : Visits start x rows := by
  induction ok with
  | done => exact .done
  | skip _ _ ih => exact ih
  | push yes _ _ ih => exact .more (toRow yes accept) ih

def Prototypes (x : One) :=
  let rows := selected ErrorIdentity.kinds
  Select ErrorIdentity.kinds rows ∧ rows.length = 8 ∧ Visits start x rows

theorem prototypes (accept : Agrees x) : Prototypes x :=
  ⟨selects _,rfl,(selects _).visits accept⟩

inductive Program where
  | instances (before : Bool) (x tail : One)
  | prototypes (x : One)
  deriving Repr, Lean.ToExpr

def approved (helper : Bool) : Program → Bool
  | .instances b x tail => helper && decide (b = false ∧ x.expected = Spec.fresh x.value ∧
      tail.expected = Spec.fresh tail.value)
  | .prototypes x => helper && decide (x.expected = Spec.fresh x.value)

def Observed (helper : Bool) (p : Program) := helper = true ∧ StackAccess.Visible .set ∧
  match p with
  | .instances b x tail => b = false ∧ Agrees x ∧ Instances x tail
  | .prototypes x => Agrees x ∧ Prototypes x

theorem approved_iff : approved helper p = true ↔ Observed helper p := by
  cases p with
  | instances b x tail =>
    rw [approved,Bool.and_eq_true,decide_eq_true_eq,agrees]
    constructor
    · rintro ⟨yes,miss,m,p⟩
      exact ⟨yes,StackAccess.visible _,miss,m,instances m p⟩
    · rintro ⟨yes,_,miss,m,_,_,_,_,_,_,_,_,_,p,_⟩
      exact ⟨yes,miss,m,p⟩
  | prototypes x =>
    rw [approved,Bool.and_eq_true,decide_eq_true_eq,agrees]
    exact ⟨fun ok => ⟨ok.1,StackAccess.visible _,ok.2,prototypes ok.2⟩,fun ok => ⟨ok.1,ok.2.2.1⟩⟩

end JsProof.Test262.StackTable
