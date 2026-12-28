import Test262RegExpLinkAtoms

/-! The source scan and the subsequent reference pass must agree
on one table. That table sets the result array layout as well as
the numbered registers used by the search. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLink
open Objects
open Values (Text)
open Objects.RegExpLink (link Linked link_iff)

def compile (s f : Text) : Option RegExpNamedContext.Program := do
  let u ← RegExpNamePattern.alphabet f
  let (terms,names) ← sequence s.length [] s
  if 0 < names.length ∧ names.length ≤ 128 then
    return ⟨← link names terms,names,u⟩
  else none

structure Compiled (s f : Text) (q : RegExpNamedContext.Program) : Prop where
  alphabet : RegExpNamePattern.alphabet f = some q.unicode
  count : 0 < q.names.length ∧ q.names.length ≤ 128
  resolved : ∃ pieces, Sequence [] s pieces q.names ∧ Linked q.names pieces q.body

theorem compiled (ok : compile s f = some q) : Compiled s f q := by
  obtain ⟨u,mode,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨xs,ns⟩,parsed,rest⟩ := Assign.bind_some_iff.mp rest
  dsimp only at rest
  split at rest
  next good =>
    obtain ⟨e,linked,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨mode,good,xs,sequenced parsed,link_iff.mp linked⟩
  next => cases rest

end JsProof.Test262.RegExpLink
