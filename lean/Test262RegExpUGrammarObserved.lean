import Test262RegExpUGrammarCuts

/-! Separate pattern execution from comparison of long capture lists.
Both checkpoints contain the full heap, receiver identity and flags. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 30000
namespace JsProof.Test262.RegExpUGrammar
open Objects
open StringFlags (Realm)
open RegExpPointReference (Row language inspect)
open RegExpRawUnits (Ticket)
open RegExpCore (AnswerId)
open RegExpClassCapture (invoke)
open RegExpSetSite (createRx)

def matched (r : Realm) (q : Row) : Option (AnswerId × Realm) := do
  let x ← RegExpRawUnits.delimit q.source
  let (p,i,u) ← createRx language r x
  guard (Strings.allowed q.subject)
  let (a,t) ← invoke language p i q.subject u.heap
  return (a,{u with heap := t})

def compareResult (r : Realm) (a : AnswerId) (q : Row) : Option Realm := do
  let v ← inspect r.heap a q.expected
  return {r with heap := v}

theorem reconstructed (one : matched r q = some (a,t))
    (two : compareResult t a q = some u) : RegExpPointReference.step r q = some u := by
  obtain ⟨x,source,rest⟩ := Assign.bind_some_iff.mp one
  obtain ⟨⟨p,i,w⟩,entered,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,ok,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨y,h⟩,done,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact Assign.bind_some_iff.mpr ⟨_,source,Assign.bind_some_iff.mpr ⟨_,entered,
    Assign.bind_some_iff.mpr ⟨_,ok,Assign.bind_some_iff.mpr ⟨_,done,two⟩⟩⟩⟩

theorem observed (x : Ticket) (q : Row) (y : Ticket) (a : AnswerId) (t : Ticket)
    (one : matched x.restore q = some (a,t.restore))
    (two : compareResult t.restore a q = y.result)
    (frame : RegExpUnitEscape.frame y.restore = true) :
    part x [.observed q] = y.result := by
  have acted : step x.restore (.observed q) = y.result := by
    exact Assign.bind_some_iff.mpr ⟨_,reconstructed one two,Assign.bind_some_iff.mpr
      ⟨_,show guard (RegExpUnitEscape.frame y.restore = true) = some () from by rw [frame];rfl,
        rfl⟩⟩
  exact Assign.bind_some_iff.mpr ⟨_,acted,rfl⟩

end JsProof.Test262.RegExpUGrammar
