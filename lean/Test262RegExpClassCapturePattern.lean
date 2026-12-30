import Test262RegExpCell
import Test262RegExpTestCursor

/-! One capturing group over the existing Unicode term grammar.
The inner compiler does not accept nested capturing syntax, so slot
one is the only nonzero slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpClassCapture
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open RegExpLiveCursor (place Placed placed safe)
open RegExpSteps (ops)
open RegExpSetSite (Literal createRx entered Entered)
open RegExpCursor (Method)
open RegExpCore (Code AnswerId)
open RegExpExecArguments (read Saw saw)
open RegExpExec (lastKey)

def unwrap : Text → Option Text
  | 40 :: tail => do
    let 41 :: rest := tail.reverse | none
    return rest.reverse
  | _ => none

def compile (s f : Text) : Option Code := do
  let x ← unwrap s
  let .full p ← RegExpCodePoint.compile x f | none
  return ⟨.group 1 p.pattern,1,p.global,p.sticky,false⟩

def language : RegExpSetSite.Language Code where
  compile := compile
  accepts := RegExpUnicode.allowed
  run := RegExpUnicode.run .ecma2025 ops
  Executed := RegExpUnicode.Executed .ecma2025 ops
  checked := RegExpUnicode.run_iff

theorem decoded (made : compile s f = some p) :
    ∃ body fs e, unwrap s = some body ∧ fs.map Char.toNat = f ∧
      RegExpContext.Syntax.flags (bytes "guys") fs = true ∧ fs.contains 'u' = true ∧
      RegExpCodePoint.Terms (fs.contains 's') body .empty e ∧
      p = ⟨.group 1 e,1,fs.contains 'g',fs.contains 'y',false⟩ := by
  obtain ⟨body,openGroup,step⟩ := Assign.bind_some_iff.mp made
  obtain ⟨raw,inside,done⟩ := Assign.bind_some_iff.mp step
  cases raw with
  | folding => cases done
  | full code =>
    obtain ⟨fs,eq,flags,u,_,_,_,e,valid,rfl⟩ := RegExpCodePoint.full inside
    cases done
    exact ⟨body,fs,e,openGroup,eq,flags,u,valid,rfl⟩

theorem null_item (tail : Text) :
    Objects.RegExpCharacter.item true (92::48::93::tail) =
      some (.atom (.literal 0),93::tail) := rfl

theorem singleton (c u : Nat) :
    RegExpCore.Class.accepts ⟨[.atom (.literal c)],false⟩ false u = true ↔ u = c := by
  change ((decide (u = c) || false) || false) = true ↔ _
  rw [Bool.or_false,Bool.or_false]
  exact ⟨of_decide_eq_true,fun eq => decide_eq_true eq⟩

end JsProof.Test262.RegExpClassCapture
