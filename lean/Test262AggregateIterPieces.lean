import Test262AggregateIter

/-!
Replay the failure sequence as complete declaration-plus-assertion pairs separated by literal line feeds. Every leaf consumes all of its own tokens including the final semicolon. Each edge retains the exact separator. The second profile check compares the echoed spelling to the authenticated Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

def decode (s : String) : Option Check := do
  let tokens ← (lex s).toOption
  let (x,[]) ← unitCase tokens | none
  return x

inductive Sections : String → List Check → Prop where
  | single : decode source = some x → Sections source [x]
  | pair : Sections a xs → Sections b ys → Sections (a ++ "\n" ++ b) (xs ++ ys)

structure ScriptTree where
  body : String
  statements : List Check
  syntaxProof : Sections body statements

def leaf (s : String) (x : Check) (checked : decode s = some x) : ScriptTree :=
  ⟨s,[x],.single checked⟩

def pair (a b : ScriptTree) : ScriptTree :=
  ⟨_,_,.pair a.syntaxProof b.syntaxProof⟩

theorem Sections.nonempty (ok : Sections s xs) : xs ≠ [] := by
  induction ok with
  | single => intro eq; cases eq
  | pair _ _ ih _ => exact List.append_ne_nil_of_left_ne_nil ih _

def FailurePass (strict : Bool) (effective : String) :=
  ∃ header body cases, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    Sections body cases ∧ Series cases 1

theorem failures {raw header : String} (tree : ScriptTree)
    (bind : raw = header ++ tree.body) (comment : headerOK header = true)
    (checked : approved .failures (.failures tree.statements) = true) (strict : Bool) :
    FailurePass strict (script strict raw) :=
  ⟨header,tree.body,tree.statements,congrArg (script strict) bind,comment,tree.syntaxProof,
   (approved_iff.mp checked).2⟩

theorem FailurePass.replay (pass : FailurePass strict effective) :
    ∃ tree : ScriptTree, ∃ header, effective = script strict (header ++ tree.body) ∧
      headerOK header = true ∧ approved .failures (.failures tree.statements) = true := by
  obtain ⟨header,body,cases,eq,ok,source,series⟩ := pass
  exact ⟨⟨body,cases,source⟩,header,eq,ok,approved_iff.mpr ⟨rfl,series⟩⟩

end JsProof.Test262.AggregateIter
