import Test262RegExpDollarSuffixMethod

/-! The descriptor reads supply the length and position after
RegExpExec. The material may report a match beyond the subject. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpDollarSuffix
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text Frame library)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)
open RegExpReplace (apostrophe Extracted Prepared)
open RegExpSubstitution (Applied)

def render (r : Row) (fn : ObjectId) (h : World) : Option (Text × World) := do
  guard (Strings.allowed r.subject)
  let a := installed r fn
  let (.normal (.primitive (.text [])),u) ← RegExpFlags.access a.exec.getter a.flagsGetter
    a.exec.fuel h rx Strings.Protocol.flags | none
  let (j,v) ← runExec r fn u
  let (.normal m,t) ← RegExpReplace.extract a.exec budget r.subject.length j v | none
  guard (decide (m.groups = .undef))
  return (m.painted r.subject,t)

def Rendered (r : Row) (fn : ObjectId) (h : World) (out : Text) (t : World) :=
  let a := installed r fn
  ∃ u j v m, RegExpFlags.Accessed a.exec.getter a.flagsGetter a.exec.fuel h rx
    Strings.Protocol.flags (.normal (text []),u) ∧
    Called r fn u j v ∧ Extracted a.exec budget r.subject.length j v (.normal m,t) ∧
    m.groups = .undef ∧ out = m.painted r.subject ∧
    (r.subject.length ≤ m.position + m.matched.length → out = r.subject.take m.position)

theorem template (r : Row) (fn : ObjectId) (h : World) :
    Prepared (installed r fn) h (text apostrophe) (.normal (.template apostrophe),h) := by
  rw [Prepared,ite_eq_right (show ¬ RegExpReplace.callable (installed r fn) h (text apostrophe) = true
    from by intro bad;cases bad)]
  exact .normal (a := apostrophe) (RegExpReset.text rfl _ _) rfl

theorem rendered (ok : render r fn h = some (out,t)) :
    Rendered r fn h out t ∧ Applied (installed r fn) h (.object rx) (text r.subject)
      (text apostrophe) (.normal (text out),t) := by
  obtain ⟨_,allowed,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,flags,c⟩ := Assign.bind_some_iff.mp b
  split at c
  next u =>
    obtain ⟨⟨j,v⟩,hit,d⟩ := Assign.bind_some_iff.mp c
    obtain ⟨_,got,e⟩ := Assign.bind_some_iff.mp d
    split at e
    next m w =>
      obtain ⟨_,normal,done⟩ := Assign.bind_some_iff.mp e
      cases done
      have plain := of_decide_eq_true (GeneratorMeta.guarded normal)
      have read := RegExpFlags.access_iff.mp flags
      obtain ⟨call,execution⟩ := called hit
      have extracted := RegExpReplace.extract_iff.mp got
      let a := installed r fn
      let q := Objects.RegExpMatches.request rx r.subject []
      have scan : RegExpReplace.Scanned a.exec q (a.budget r.subject) u (.normal [j],v) :=
        RegExpReplace.scan_iff.mp (RegExpReplace.single (q := q) (fuel := r.subject.length+1) rfl execution)
      have subject := RegExpReset.text (GeneratorMeta.guarded allowed) a h
      have emptyFlags := RegExpReset.text (s := []) rfl a u
      refine ⟨⟨u,j,v,m,read,call,extracted,plain,rfl,fun past => RegExpReplace.outside_painted past⟩,
        .normal subject (.normal (template r fn h)
          (.normal read (.normal emptyFlags (.normal scan ?_))))⟩
      rw [RegExpReplace.Finished]
      exact .normal (RegExpReplace.rendered_suffix extracted plain unboxed) rfl
    next => cases e
  next => cases c

end JsProof.Test262.RegExpDollarSuffix
