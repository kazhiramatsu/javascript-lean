import Test262RegExpNameReplacePattern

/-! Direct computed symbol replacement. Use the ordinary Symbol
global, its well-known replace value and the method of the newly
allocated RegExp object. Both numbered and named templates consume
the actual arrays returned by dynamic RegExpExec. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpNameReplace
open Objects
open Values (Text)
open RegExpMatch (resolve Resolved resolved)
open RegExpSubstitution (Applied applyCall applied_iff)
open RegExpNameCreate (create Created created)
open RegExpTemplate (Frame text library)
open StringScripts (World)
open RegExpIterator (symbolId)

def initial : World :=
  let h := RegExpTemplate.initial
  h.setNode symbolId (RegExpProtocol.add ((h.node symbolId).getD {}) .replace)

def path (i : ObjectId) := RegExpProtocol.Kind.replace.path i

theorem linked : Resolved initial (path StringFlags.prototype) ∧
    RegExpTemplate.baseRef.Read initial :=
  ⟨resolved rfl,RegExpMatch.Lookup.read rfl⟩

structure Input where
  pattern : Text
  flags : Text
  subject : Text
  template : Text
  deriving Lean.ToExpr

def Input.source (q : Input) : RegExpNameCreate.Source := ⟨true,⟨q.pattern,some q.flags⟩⟩

def replace (q : Input) (h : World) : Option (Text × World) := do
  let (x,t) ← create compile q.source h
  if resolve t (path x.id) then
    let (.normal (.primitive (.text actual)),u) ←
      applyCall (library x) t (.object x.id) (text q.subject) (text q.template) | none
    return (actual,u)
  none

def Replaced (q : Input) (h : World) (actual : Text) (u : World) :=
  ∃ x t, Created compile q.source h x t ∧ Resolved t (path x.id) ∧
    RegExpLabel.flags q.flags = true ∧
    body q.pattern = some (x.pattern.body,x.pattern.names) ∧
    x.pattern.code.global = q.flags.contains 103 ∧ x.pattern.unicode = q.flags.contains 117 ∧
    Applied (library x) t (.object x.id) (text q.subject) (text q.template) (.normal (text actual),u)

theorem replaced (ok : replace q h = some (actual,u)) : Replaced q h actual u := by
  unfold replace at ok
  obtain ⟨⟨x,t⟩,ready,more⟩ := Assign.bind_some_iff.mp ok
  dsimp only at more
  split at more
  next found =>
    obtain ⟨_,applied,done⟩ := Assign.bind_some_iff.mp more
    split at done
    next =>
      cases done
      have made := created ready
      obtain ⟨flags,grammar,_,_,global,mode⟩ := faithful made.code
      exact ⟨x,t,made,resolved found,flags,grammar,global,mode,applied_iff.mp applied⟩
    next => cases done
  next => cases more

end JsProof.Test262.RegExpNameReplace
