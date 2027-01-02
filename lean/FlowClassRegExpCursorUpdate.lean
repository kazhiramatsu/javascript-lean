import FlowClassRegExpUnicodeScan

/-! Factor the lastIndex lookup and ToNumber call away from the search.
    Both the named and indexed matchers take the updated heap at entry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
open RegExpCore (Hit AnswerId)
open RegExpUnit (Ops)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def fromCursor (m : Methods S Q R) (ops : Ops S) (i : ObjectId) (allowed : Bool)
    (resume : Number → Code S Q R AnswerId) : Code S Q R AnswerId :=
  if allowed then
    next (OrdinaryAccess.get m.getter i RegExpExec.lastKey (.object i) ops.fuel) fun v =>
      next (number m.conversion ops.strings v) resume
  else .blocked "unsupported pattern or input"

theorem fromCursor_iff (ok : Models sys m ops) (i allowed)
    {resume : Number → Code S Q R AnswerId}
    {finish : Number → Heap S → Option (Outcome S AnswerId)}
    (last : ∀ n, Implements sys (resume n) (finish n)) :
    Implements sys (fromCursor m ops i allowed resume) fun h =>
      if allowed then
        Outcome.after (Objects.get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel)
          fun v t => Outcome.after (Strings.toNumber ops.strings t v) finish
      else none := by
  intro h out t
  rw [fromCursor]
  cases allowed
  · exact Implements.blocked _
  · exact chain (OrdinaryAccess.get_iff ok.getter i RegExpExec.lastKey (.object i) ops.fuel)
      (k := fun v => next (number m.conversion ops.strings v) resume)
      (g := fun v u => Outcome.after (Strings.toNumber ops.strings u v) finish)
      (fun v => chain (number_iff ok.conversion v) last)

def ordered (search : Plan (Heap S) Q R (Option Hit)) (finish : Option Hit → Code S Q R AnswerId) :=
  search.bind fun r =>
    if RegExpUnicode.forward r then finish r else .blocked "reversed capture range"

theorem ordered_iff {search : Plan (Heap S) Q R (Option Hit)}
    {finish : Option Hit → Code S Q R AnswerId}
    {commit : Option Hit → Heap S → Option (Outcome S AnswerId)} {found : Option Hit}
    (actual : Implements sys search (fun h => some (found,h)))
    (done : ∀ r, Implements sys (finish r) (commit r)) :
    Implements sys (ordered search finish)
      fun h => if RegExpUnicode.forward found then commit found h else none := by
  refine Implements.bind actual
    (next := fun r h => if RegExpUnicode.forward r then commit r h else none) ?_
  intro r h out t
  cases RegExpUnicode.forward r
  · exact Implements.blocked _
  · exact done r

end JsProof.Flow.PatternActions
