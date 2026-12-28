import Test262RegExpSpaceRealm

/-! Resolve the String method before evaluating its arguments.
Literal creation precedes the well-known symbol call, which invokes
RegExpExec dynamically for all matches through the terminal failure. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSpace
open Objects
open Values (Text)
open StringScripts (World)
open RegExpTemplate (Call text library site protocol dispatch arguments)
open RegExpNameCreate (create Created created)
open RegExpSpaceClass (compile spelling program)
open Strings.Protocol (getV)

structure Query where
  subject : Text
  inverted : Bool
  template : Text
  deriving Lean.ToExpr

def Query.literal (q : Query) : RegExpNameCreate.Source :=
  ⟨true,⟨spelling q.inverted,some [103]⟩⟩

def Query.call (q : Query) : Call := ⟨false,q.subject,q.template⟩

def invoke (q : Query) (h : World) : Option (Text × World) := do
  let u ← StringTrim.locate (site false) h (text q.subject)
  let (x,v) ← create compile q.literal u
  let (.normal (some (.primitive (.text result))),t) ←
    Strings.Protocol.run .es2025 (protocol x) (q.call.request x) v | none
  return (result,t)

def Invoked (q : Query) (h : World) (s : Text) (t : World) :=
  ∃ u x v, StringMethodLoan.Resolved (site false) h (text q.subject) u ∧
    Created compile q.literal u x v ∧ x.pattern = program q.inverted ∧
    Strings.Protocol.Executed .es2025 (protocol x) (q.call.request x) v
      (.normal (some (text s)),t) ∧
    ∃ before w, getV (protocol x) before (q.call.request x) =
      some (.normal (.object StringFlags.replace),w) ∧
      RegExpSubstitution.Applied (library x) w (.object x.id)
        (text q.subject) (text q.template) (.normal (text s),t)

theorem invoked (ok : invoke q h = some (s,t)) : Invoked q h s t := by
  obtain ⟨u,found,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,v⟩,allocated,rest⟩ := Assign.bind_some_iff.mp next
  have made := created allocated
  have eq : x.pattern = program q.inverted :=
    Option.some.inj (made.code.symm.trans (RegExpSpaceClass.compiled q.inverted))
  obtain ⟨_,sent,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next =>
    cases last
    have ran := Strings.Protocol.run_iff.mp sent
    obtain ⟨before,fn,w,read,_,_,hit⟩ := ran.returned
    refine ⟨u,x,v,StringTrim.located found,made,eq,ran,before,w,?_⟩
    rw [arguments] at hit
    change dispatch x w fn (.object x.id) [text q.subject,text q.template] = _ at hit
    rw [dispatch] at hit
    split at hit
    next same => subst fn;exact ⟨read,RegExpSubstitution.applied_iff.mp hit⟩
    next => cases hit
  next => cases last

end JsProof.Test262.RegExpSpace
