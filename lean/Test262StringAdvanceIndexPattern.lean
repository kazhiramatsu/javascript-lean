import Test262RegExpUnicodeMatchScalar
import Test262RegExpUnicodeSplitSite
import Test262StringProtocolOverrideRealm
import Test262StringNormalArgumentRealm
import Test262RegExpGroupViewArrays
import Test262RegExpSetSite
import Test262RegExpCodePointTerm
import Test262RegExpArrowScan
import ObjectRegExpRangeInvalid

/-! An ordered disjunction, including empty alternatives. Each
nonempty branch is built with the Unicode atom grammar. The left
alternative wins before a later empty match is considered. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.StringAdvanceIndex
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpTemplate (text)
open RegExpCore (Code Pattern)
open RegExpProtocol (Instance)
open StringProtocolOverride (protocol site)
open StringNormalArgument (method found)
open Objects.Strings
open RegExpSetSite (Literal Entered createRx entered)

def expression (p : Pattern) : Nat → Text → Option Pattern
  | 0,_ => none
  | n+1,s => match s with
    | [] => some p
    | 124::tail => do return .alt p (← expression .empty n tail)
    | _ => do
      let (q,t) ← RegExpCodePoint.term false s
      expression (RegExpSyntax.join p q) n t

inductive Parsed : Pattern → Text → Pattern → Prop where
  | done : Parsed p [] p
  | branch : Parsed .empty xs q → Parsed p (124::xs) (.alt p q)
  | next : RegExpCodePoint.term false s = some (q,t) →
      Parsed (RegExpSyntax.join p q) t r → Parsed p s r

theorem parsed (ok : expression p n s = some q) : Parsed p s q := by
  induction n generalizing p s q with
  | zero => cases ok
  | succ n ih =>
    unfold expression at ok
    split at ok
    next => cases ok;exact .done
    next =>
      obtain ⟨r,rest,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .branch (ih rest)
    next =>
      obtain ⟨⟨_,_⟩,part,tail⟩ := Assign.bind_some_iff.mp ok
      exact .next part (ih tail)

def flags (f : Text) := decide (f = [117] ∨ f = [103,117] ∨ f = [117,103])

def compile (s opts : Text) : Option Code := do
  guard (flags opts && RegExpUnicode.checked s && decide (0 < s.length ∧ s.length ≤ 256))
  let p ← expression .empty (s.length+1) s
  return ⟨p,0,opts.contains 103,false,false⟩

theorem compiled (ok : compile s opts = some c) :
    flags opts = true ∧ Text.Valid s ∧ 0 < s.length ∧ s.length ≤ 256 ∧
      ∃ p, Parsed .empty s p ∧ c = ⟨p,0,opts.contains 103,false,false⟩ := by
  obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,hit,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  obtain ⟨good,size⟩ := Bool.and_eq_true_iff.mp (RegExpRangeInvalid.guarded valid)
  obtain ⟨allowed,units⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨lo,hi⟩ := of_decide_eq_true size
  exact ⟨allowed,RegExpUnicode.valid units,lo,hi,p,parsed hit,rfl⟩

def language : RegExpSetSite.Language Code :=
  ⟨compile,RegExpUnicode.allowed,RegExpUnicode.run .ecma2025 RegExpSteps.ops,
    RegExpUnicode.Executed .ecma2025 RegExpSteps.ops,RegExpUnicode.run_iff⟩

end JsProof.Test262.StringAdvanceIndex
