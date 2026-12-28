import Test262RegExpPatternDynamic

/-! Resolve the String member, evaluate the literal and use the
selected @@replace hook with the same subject and template. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPatternReplace
open Objects
open Values (Text)
open StringScripts (World)
open RegExpTemplate (Call text site arguments)
open RegExpPatternSource (Source enter Entered entered library protocol dispatch)
open Strings.Protocol (getV)

structure Query where
  method : Call
  source : Source
  deriving Lean.ToExpr

def invoke (q : Query) (h : World) : Option (Text × World) := do
  let a := q.method
  let u ← StringTrim.locate (site a.all) h (text a.subject)
  let (x,p,v) ← enter q.source u
  let (.normal (some (.primitive (.text s))),t) ←
    Strings.Protocol.run .es2025 (protocol x p) (a.request x) v | none
  return (s,t)

def Invoked (q : Query) (h : World) (s : Text) (t : World) :=
  let a := q.method
  ∃ u x p v, StringMethodLoan.Resolved (site a.all) h (text a.subject) u ∧
    Entered q.source u x p v ∧
    Strings.Protocol.Executed .es2025 (protocol x p) (a.request x) v
      (.normal (some (text s)),t) ∧
    ∃ before w, getV (protocol x p) before (a.request x) =
      some (.normal (.object StringFlags.replace),w) ∧
      RegExpSubstitution.Applied (library x p) w (.object x.id)
        (text a.subject) (text a.template) (.normal (text s),t)

theorem invoked (ok : invoke q h = some (s,t)) : Invoked q h s t := by
  obtain ⟨u,found,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,p,v⟩,allocated,rest⟩ := Assign.bind_some_iff.mp next
  obtain ⟨_,sent,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next =>
    cases last
    have ran := Strings.Protocol.run_iff.mp sent
    obtain ⟨before,fn,w,read,_,_,hit⟩ := ran.returned
    refine ⟨u,x,p,v,StringTrim.located found,entered allocated,ran,before,w,?_⟩
    rw [arguments] at hit
    change dispatch x p w fn (.object x.id) [text q.method.subject,text q.method.template] = _ at hit
    rw [dispatch] at hit
    split at hit
    next same => subst fn;exact ⟨read,RegExpSubstitution.applied_iff.mp hit⟩
    next => cases hit
  next => cases last

end JsProof.Test262.RegExpPatternReplace
