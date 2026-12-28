import Test262ComputedNumericParse
import ObjectModel

/-!
The semantic property name relation ranges over all shortest alternatives. Every accepted declaration or reference has a witness and a unique spelling. Own data writes happen in source order, including replacements at the zero key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedNumeric
open Values (Number Text)
open Values.Binary64 (units infinity distance)
open Decimal (Nearest point point_lt error scale)

open Objects (Object Descriptor Key)

/-- The positive finite case allows *any* shortest coefficient, with no
    tie-breaking preference. The computed key must agree with them all. -/
def Numeric.Allowed (text : Text) : Numeric → Prop
  | .zero _ => text = [48]
  | .nan => text = [78,97,78]
  | .infinite negative =>
    text = NumberText.signed negative [73,110,102,105,110,105,116,121]
  | .finiteDecimal negative s e =>
    Decimal.ofParts negative s e = some (Number.fromMagnitude negative (magnitude s e)) ∧
    0 < magnitude s e ∧ magnitude s e < infinity ∧
    ∃ j c p q, Shortest (magnitude s e) j c p q ∧
      NumberText.signed negative (NumberText.layout (fixed c p q)) = text

theorem Numeric.all_spellings {n : Numeric} {text} (hit : n.key = some text) (other : Text) :
    n.Allowed other ↔ other = text := by
  cases n with
  | zero sign => cases hit; rfl
  | infinite sign => cases sign <;> cases hit <;> rfl
  | nan => cases hit; rfl
  | finiteDecimal sign s e =>
    obtain ⟨num,pos,fin,k,c,u,v,own,_,all⟩ := finite_unique hit
    constructor
    · rintro ⟨_,_,_,j,x,p,q,alt,eq⟩
      exact eq.symm.trans (all j x p q alt).2.2.2.2
    · rintro rfl
      exact ⟨num,pos,fin,k,c,u,v,own,(all k c u v own).2.2.2.2⟩

def Access.Allowed (text : Text) : Access → Prop
  | .text expected => text = expected
  | .numeric n => n.Allowed text

theorem Access.all_spellings {a : Access} {text} (hit : a.key = some text) (other : Text) :
    a.Allowed other ↔ other = text := by
  cases a with
  | text s => cases hit; rfl
  | numeric n => exact Numeric.all_spellings (n := n) hit other

def data (s : Text) := Descriptor.fresh (.primitive (.text s))

def install (o : Object) : List Entry → Option Object
  | [] => some o
  | e::es => do
    let k ← e.name.key
    install (o.put (.string k) (data e.value)) es

/-- A descriptor update at any permitted key is the same update. -/
inductive Installed : Object → List Entry → Object → Prop
  | done : Installed o [] o
  | step {e : Entry} : e.name.key = some k →
      (∀ s, e.name.Allowed s ↔ s = k) →
      Installed (o.put (.string k) (data e.value)) tail final →
      Installed o (e::tail) final

theorem install_iff {o es final} : install o es = some final ↔ Installed o es final := by
  constructor
  · intro ok
    induction es generalizing o with
    | nil => cases ok; exact .done
    | cons e es ih =>
      cases found : e.name.key with
      | none => rw [install,found] at ok; cases ok
      | some k =>
        rw [install,found] at ok
        exact .step found (Numeric.all_spellings found) (ih ok)
  · intro steps
    induction steps with
    | done => rfl
    | step found _ _ ih => rw [install,found];exact ih

def observe (o : Object) (p : Probe) : Bool :=
  match p.name.key with
  | none => false
  | some k => decide (o.own (.string k) = some (data p.expected))

def Observed (o : Object) (p : Probe) :=
  ∃ k, p.name.key = some k ∧ (∀ s, p.name.Allowed s ↔ s = k) ∧
    o.own (.string k) = some (data p.expected)

theorem observe_iff {o p} : observe o p = true ↔ Observed o p := by
  constructor
  · intro ok
    cases name : p.name.key with
    | none => rw [observe,name] at ok; cases ok
    | some k =>
      rw [observe,name] at ok
      exact ⟨k,name,Access.all_spellings name,of_decide_eq_true ok⟩
  · rintro ⟨k,name,_,hit⟩
    rw [observe,name]
    exact decide_eq_true hit

theorem Observed.independent {o p} (ok : Observed o p) {s} (key : p.name.Allowed s) :
    o.own (.string s) = some (data p.expected) := by
  obtain ⟨k,_,unique,read⟩ := ok
  rw [(unique s).mp key]
  exact read

end JsProof.Test262.ComputedNumeric
