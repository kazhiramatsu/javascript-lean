import Test262IteratorProposalRealm

/-! The same method entries drive the property helper and the
proposal realm. Instantiate the helper on the actual prototype
or the actual method, selected by its unambiguous property path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalProperties
open Objects (Calls)
open IteratorProposal (Method table initial owner attributeKey)
open JsProof.Test262.Properties (Statement Completes Site Field)

def sameKey (s : Statement) :=
  match Properties.lookup table s with
  | some p =>
    match IteratorProposal.ofName p.entry.name with
    | some m => decide (s.key = attributeKey m p.field)
    | none => false
  | none => false

def check (ss : List Statement) := Properties.check table ss && ss.all sameKey

theorem row {entry : Properties.Method} (member : entry ∈ table) :
    ∃ m : Method, entry = m.entry := by
  cases member with
  | head => exact ⟨.includes,rfl⟩
  | tail _ m =>
    cases m with
    | head => exact ⟨.chunks,rfl⟩
    | tail _ last =>
      cases last with
      | head => exact ⟨.windows,rfl⟩
      | tail _ never => cases never

theorem site {m : Method} {s : Statement} {f : Field}
    (hit : Properties.lookup table s = some ⟨m.entry,f⟩) (ok : sameKey s = true) :
    s.key = attributeKey m f := by
  rw [sameKey,hit] at ok
  change (match IteratorProposal.ofName m.name with
    | some n => decide (s.key = attributeKey n f)
    | none => false) = true at ok
  rw [IteratorProposal.named] at ok
  exact of_decide_eq_true ok

def Verified (s : Statement) :=
  ∃ (m : Method) (f : Field), IteratorProposal.Bound m ∧
    Properties.lookup table s = some ⟨m.entry,f⟩ ∧
    Properties.Matches s ⟨m.entry,f⟩ ∧
    ∀ call : Calls IteratorTrace.Cell, ∃ after,
      Properties.Probed call initial (owner m f) s.key
        ((Site.mk m.entry f).original m.id) (Site.mk m.entry f).trial (Site.mk m.entry f).writable after

theorem verified {s : Statement} (ok : s.normal table) (same : sameKey s = true) : Verified s := by
  obtain ⟨⟨entry,f⟩,lookup,member,_,_,_,matches_,execute⟩ := ok
  obtain ⟨m,eq⟩ := row member
  change entry = m.entry at eq
  subst entry
  refine ⟨m,f,IteratorProposal.bound m,lookup,matches_,?_⟩
  intro ops
  obtain ⟨o,node,own⟩ := IteratorProposal.attributes m f
  apply execute _ ops initial _ m.id o node
  rw [site lookup same]
  exact own

def Diagnostic (strict : Bool) (effective : String) :=
  ∃ ts s, Lexed strict effective ts ∧ Properties.parse ts = some [s] ∧
    Completes table [s] ∧ Verified s

theorem diagnostic_both {src header body : String} {ts : Values.Source.Tokens}
    {ss : List Statement}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : Values.Source.lexAll body = .ok ts) (parsed : Properties.parse ts = some ss)
    (accepted : check ss = true) (strict : Bool) : Diagnostic strict (script strict src) := by
  have ⟨valid,keys⟩ := Bool.and_eq_true_iff.mp accepted
  have done := (Properties.completes_iff table ss).mp valid
  cases done with
  | single ok =>
    exact ⟨ts,_,lexed joined comment lex strict,parsed,.single ok,verified ok (Bool.and_eq_true_iff.mp keys).1⟩

end JsProof.Test262.IteratorProposalProperties
