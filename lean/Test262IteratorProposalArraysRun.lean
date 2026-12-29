import Test262IteratorProposalArraysValues

/-! Every values() acquires a fresh array iterator. The source
identity and next index live in its private register. The iterator
has no return property, so an early match preserves its cursor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.IteratorProposalArrays
open Objects
open IteratorTrace (Memory Cell Response data root stuck)
open IteratorMapped (openArray advance)
open IteratorProposal (Method)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead)
open Iteration.Proposal (Notice Plan validate start scan beginAt)

def invoke (i : ObjectId) : Calls Cell := fun fn self args h =>
  if fn = IteratorStream.arrayNext ∧ self = .object i ∧ args = [] then
    (advance i h).getD (stuck h)
  else
    let fresh := (stuck h).2.allocate {prototype := some root}
    (.throwValue (.object fresh.1),fresh.2)

def hooks (i : ObjectId) : Assignment.Closing.Hooks Cell :=
  ⟨invoke i,fun _ f => f == IteratorStream.arrayNext⟩

def context (i : ObjectId) : Iteration.Guard.Context Cell :=
  {IteratorInputs.context with hooks := hooks i}

theorem invoked {i fn self args h}
    (ok : (data (invoke i fn self args h).2).invalid = false) :
    fn = IteratorStream.arrayNext ∧ self = .object i ∧ args = [] ∧
      advance i h = some (invoke i fn self args h) := by
  unfold invoke at ok ⊢
  split
  next same =>
    rw [ite_eq_left same] at ok
    cases ran : advance i h with
    | none => rw [ran] at ok; cases ok
    | some out => exact ⟨same.1,same.2.1,same.2.2,rfl⟩
  next diff => rw [ite_eq_right diff] at ok; cases ok

def result (b : Bool) : Notice := if b then .found else .endOfInput

def compareResult (b : Bool) : Objects.Completion Notice → Bool
  | .normal .found => b
  | .normal .endOfInput => !b
  | _ => false

theorem compared {b out} (ok : compareResult b out = true) : out = .normal (result b) := by
  cases out with
  | normal answer =>
    cases answer <;> cases b <;> first | rfl | cases ok
  | _ => cases ok

def evaluate (s : Store) (q : Query) : Option Store := do
  let (a,t) ← source s q.source
  let (b,u) ← openArray t.heap a none
  let it := b.source
  guard (decide (staticRead u it (key "includes") = some (.object Method.includes.id)))
  let (item,v) ← eval {t with heap := u} q.item
  let skip ← q.skip.eval
  let .accept p := validate (.includes item skip) | none
  let (.normal (_,r),h) ← start (context it) v.heap (.includes item skip) (.object it) | none
  let (answer,z) ← scan (hooks it) r 20 (beginAt p) h
  guard (compareResult q.expected answer)
  guard (decide ((data z).invalid = false))
  return {v with heap := z}

def run : Store → List Query → Option Store
  | s,[] => some s
  | s,q::qs => (evaluate s q).bind fun t => run t qs

def execute (p : Program) : Option Store := do
  let t ← declarations initial p.declarations
  run t p.queries

def check (p : Program) := (execute p).isSome

end JsProof.Test262.IteratorProposalArrays
