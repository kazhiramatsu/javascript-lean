import Test262RegExpSplitDeletedMethod

/-! Check the constructor read back through the thrown object's
prototype. The selected class and invoked method come from the
source; an uncaught or unexpected completion cannot pass. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitDeleted
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)

structure Program where
  source : Source
  input : Text
  syntaxExpected : Bool
  deriving Repr, Lean.ToExpr

def run (p : Program) : Option World := do
  let h ← RegExpTextSeparator.lookup erased (text p.input)
  let (lit,i,r) ← make p.source h
  let (j,t) ← invoke r p.source lit i p.input
  if (caught j).check t && decide ((caught j).value = (named p.syntaxExpected).value)
    then some t else none

def check (p : Program) := Strings.allowed p.input && (run p).isSome

def Verified (p : Program) :=
  ∀ strict, Prototype initial initial ∧ Deletion.Removed initial owner slot (.normal true,erased) ∧
    Deletion.enforce strict (.normal true,erased) = (.normal true,erased) ∧
    (named p.syntaxExpected).Read erased ∧
    ∃ h lit i r j t, StringSplit.Lookup erased StringSplit.splitKey
      (.object RegExpTextSeparator.methodId) (text p.input) h ∧
    Created p.source h lit i r ∧ Threw r p.source lit i p.input j t ∧
    (caught j).Read t ∧ (caught j).value = (named p.syntaxExpected).value

theorem verified (ok : check p = true) : Verified p := by
  intro strict
  obtain ⟨proto,_,_,did,mode,expected,_⟩ := deleted strict p.syntaxExpected
  refine ⟨proto,did,mode,expected,?_⟩
  obtain ⟨valid,done⟩ := Bool.and_eq_true_iff.mp ok
  cases hr : run p with
  | none => rw [hr] at done; cases done
  | some t =>
    unfold run at hr
    obtain ⟨h,look,hr⟩ := Assign.bind_some_iff.mp hr
    obtain ⟨⟨lit,i,r⟩,made,hr⟩ := Assign.bind_some_iff.mp hr
    obtain ⟨⟨j,u⟩,work,hr⟩ := Assign.bind_some_iff.mp hr
    dsimp only at hr
    split at hr
    next saw =>
      obtain ⟨hit,kind⟩ := Bool.and_eq_true_iff.mp saw
      exact ⟨h,lit,i,r,j,u,RegExpTextSeparator.looked look,created made,threw valid work,
        Lookup.read hit,of_decide_eq_true kind⟩
    next => cases hr

end JsProof.Test262.RegExpSplitDeleted
