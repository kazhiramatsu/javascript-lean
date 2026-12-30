import ObjectRegExpPointReference
import Test262RegExpUnitEscapeCuts
import Test262RegExpLink

/-! Single-level capture groups, assertions and decimal references
over the existing Unicode term grammar. A ControlLetter adds one
literal matched by its code unit modulo 32. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpPointReference
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern AnswerId)
open Objects.RegExpContext (Term)
open Objects.RegExpLink (Piece Linked link link_iff)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpSteps (ops)

def letter (u : Nat) : Bool :=
  (65 ≤ u && u ≤ 90) || (97 ≤ u && u ≤ 122)

def control (u : Nat) (t : Text) := do
  guard (letter u)
  RegExpCodePoint.quantify ⟨[.atom (.literal (u % 32))],false⟩ t

def basic : Text → Option (Pattern × Text)
  | 92::99::u::tail => control u tail
  | 91::92::99::u::93::tail => control u tail
  | xs => RegExpCodePoint.term false xs

theorem controlled (yes : letter u = true) (t : Text) :
    basic (92::99::u::t) = RegExpCodePoint.quantify ⟨[.atom (.literal (u % 32))],false⟩ t ∧
    basic (91::92::99::u::93::t) = basic (92::99::u::t) := by
  constructor
  · rw [basic,control,yes];rfl
  · rfl

def digits : Text → Option (Nat × Text)
  | a::more => do
    guard (49 ≤ a ∧ a ≤ 57)
    match more with
    | [] => some (a-48,[])
    | b::ts => do
      if RegExpLabel.digit b then
        guard (!ts.head?.any RegExpLabel.digit)
        return (10*(a-48)+(b-48),ts)
      return (a-48,more)
  | _ => none

def inner (p : Pattern) : Nat → Text → Option (Pattern × Text)
  | 0,_ => none
  | n+1,s => match s with
    | 41::ts => some (p,ts)
    | _ => do
      let (q,t) ← basic s
      inner (RegExpSyntax.join p q) n t

inductive Inner : Text → Pattern → Pattern → Text → Prop where
  | close : Inner (41::ts) p p ts
  | next : basic s = some (q,t) → Inner t (RegExpSyntax.join p q) r v → Inner s p r v

theorem inside (ok : inner p n s = some (q,t)) : Inner s p q t := by
  induction n generalizing p s with
  | zero => cases ok
  | succ n ih =>
    unfold inner at ok
    split at ok
    next => cases ok;exact .close
    next =>
      obtain ⟨⟨_,_⟩,part,tail⟩ := Assign.bind_some_iff.mp ok
      exact .next part (ih tail)

end JsProof.Test262.RegExpPointReference
