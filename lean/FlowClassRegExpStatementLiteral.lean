import FlowClassRegExpStatementOrder

/-! Create the literal in the very same heap as the preceding statement.
    The final object, original flags, and updated scope remain available. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpContext.ContextFlow (heapCell Plan)
open Flow.Linear (Cell)
open ReturnFlowComposition (follow follow_eq)

def literalPlan (p : Program) : Plan RValue :=
  (createPlan p.literal).bind fun q => .done (.normal (some (.object q.2)))

def produced (i : ObjectId) : RValue := .normal (some (.object i))

theorem literal_iff {p h answer t} :
    Runs machine (literalPlan p) h answer t ↔
      ∃ q i, createRx h p.literal = some (q,i,t) ∧ answer = produced i := by
  constructor
  · intro run
    obtain ⟨⟨q,i⟩,_,alloc,done⟩ := Runs.bind_iff.mp run
    cases done
    exact ⟨q,i,create_iff.mp alloc,rfl⟩
  rintro ⟨q,i,ok,rfl⟩
  exact .bind (create_iff.mpr ok) .done

def body (strict : Bool) (p : Program) : Plan RValue :=
  follow (heapCell.embed (beginBody strict p.first)) (literalPlan p)

theorem first_iff {strict x r answer t} :
    Runs machine (heapCell.embed (beginBody strict x)) r answer t ↔
      answer = .normal (carry strict x) ∧ t = ⟨state r.heap x,r.scope⟩ := by
  rw [Flow.Linear.runs_iff,Cell.embedded,begin_eq]
  constructor
  · intro eq; cases eq; exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem wins (prev : Option V) (i : ObjectId) :
    BlockAbrupt.fill prev (produced i) = produced i := by cases prev <;> rfl

end JsProof.Test262.RegExpStatement.StatementFlow
