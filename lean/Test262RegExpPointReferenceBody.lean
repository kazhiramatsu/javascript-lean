import Test262RegExpPointReferenceAtom

/-! Defer the reference checks until after counting all captures.
No capture may be introduced inside an admitted assertion here. -/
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

def grouped (n : Nat) (index : Option Nat) (s : Text) : Option (Piece × Nat × Text) := do
  let (p,t) ← inner .empty (s.length+1) s
  let (q,tail) := RegExpNameGrammar.quantify (RegExpNameGrammar.wrap (.basic p) index) t
  return (.term q,n,tail)

def ahead (n : Nat) (yes : Bool) (s : Text) : Option (Piece × Nat × Text) := do
  let (p,t) ← inner .empty (s.length+1) s
  return (.term (.ahead yes (.basic p)),n,t)

def term (n : Nat) : Text → Option (Piece × Nat × Text)
  | 40::63::61::s => ahead n true s
  | 40::63::33::s => ahead n false s
  | 40::63::58::s => grouped n none s
  | 40::s => grouped (n+1) (some (n+1)) s
  | 92::a::cs => do
    if 49 ≤ a ∧ a ≤ 57 then
      let (i,t) ← digits (a::cs)
      return (.number i,n,t)
    let (p,t) ← basic (92::a::cs)
    return (.term (.basic p),n,t)
  | s => do
    let (p,t) ← basic s
    return (.term (.basic p),n,t)

def sequence (n : Nat) : Nat → Text → Option (List Piece × Nat)
  | 0,_ => none
  | fuel+1,s => match s with
    | [] => some ([],n)
    | _ => do
      let (a,k,t) ← term n s
      let (ps,m) ← sequence k fuel t
      return (a::ps,m)

inductive Seq : Nat → Text → List Piece → Nat → Prop where
  | nil : Seq n [] [] n
  | next : term n s = some (a,k,t) → Seq k t ps m → Seq n s (a::ps) m

theorem sequenced (ok : sequence n fuel s = some (ps,m)) : Seq n s ps m := by
  induction fuel generalizing n s ps with
  | zero => cases ok
  | succ fuel ih =>
    unfold sequence at ok
    split at ok
    next => cases ok;exact .nil
    next =>
      obtain ⟨⟨_,_,_⟩,head,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨_,_⟩,next,last⟩ := Assign.bind_some_iff.mp tail
      cases last
      exact .next head (ih next)

theorem not_quantifiable (ok : ahead n positive s = some (a,k,t)) :
    ∃ p, Inner s .empty p t ∧ a = .term (.ahead positive (.basic p)) ∧ k = n := by
  obtain ⟨⟨p,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨_,inside hit,rfl,rfl⟩

end JsProof.Test262.RegExpPointReference
