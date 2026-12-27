import Test262DynamicOnceCache

/-!
Projection of completed requests onto each reader. Prefixing every promise index by its client gives disjoint identities. A stable cache and read-only callbacks make the result independent of the relative progress of the two async functions. The model makes no order claim between the successful $DONE callback and the second reader's assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOnce
open ModuleDynamic (returned)
open ModuleImportSpace (namespaceValue result)

def positions (outer : Bool) (s : Schedule) : List Address :=
  [⟨outer,if s.reverse then 1 else 0⟩,⟨outer,if s.reverse then 0 else 1⟩,
   ⟨outer,inner outer+1⟩,⟨outer,inner outer+3⟩]

theorem uniquePositions (outer : Bool) (s : Schedule) : (positions outer s).Nodup := by
  obtain ⟨reverse,together,early⟩ := s
  cases outer <;> cases reverse <;> cases together <;> cases early <;> decide

def project (outer : Bool) : List (Address × Async.Outcome) → List (Address × Async.Outcome)
  | [] => []
  | r :: rs =>
    if r.1.outer = outer then r :: project outer rs
    else project outer rs

-- Each client has its own local promise addresses. Meeting both
-- projections excludes additional, dropped and duplicated responses.
def Profile.internal : Profile → Bool
  | .scriptSelf => true
  | _ => false

def Profile.count (k : Profile) : Nat := if k.internal then 8 else 4

def Answers (k : Profile) (a b : Schedule) (ids : List Address) : Prop :=
  project true (ids.map reply) = (positions true a).map reply ∧
  project false (ids.map reply) =
    (if k.internal then positions false b else []).map reply

def scripted (k : Profile) (a b : Schedule) : List Address :=
  positions true a ++ if k.internal then positions false b else []

theorem possible (k : Profile) (a b : Schedule) : Answers k a b (scripted k a b) := by
  cases k <;> exact ⟨rfl,rfl⟩

theorem splitCount (ids : List Address) :
    (project true (ids.map reply)).length + (project false (ids.map reply)).length =
      ids.length := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨outer,id⟩ := i
    cases outer with
    | false =>
      change _ + Nat.succ _ = is.length + 1
      rw [Nat.add_succ]
      exact congrArg Nat.succ ih
    | true =>
      change Nat.succ _ + _ = is.length + 1
      rw [Nat.succ_add]
      exact congrArg Nat.succ ih

theorem Answers.count {k a b ids} (h : Answers k a b ids) :
    ids.length = k.count := by
  rw [← splitCount ids,h.1,h.2]
  cases k <;> rfl

-- The promise state belongs to one chain. Code after both initial
-- imports only reads the global store. This observation is invariant
-- under every interleaving that preserves its projected local orders.
def assertion (w : World) (p : Client) :=
  ModuleGlobal.observe w.global.props p.property (.same (number p.expected))

structure CompletedLane (p : Client) (w : World) (events : List (Address × Async.Outcome))
    (outer : Bool) (s : Schedule) (r : Report) : Prop where
  input : project outer events = (positions outer s).map reply
  actual : ∃ passed, assertion w p = some passed ∧ Lane outer passed s r

structure Done (k : Profile) (p : Client) (w : World)
    (events : List (Address × Async.Outcome)) (a b : Schedule) : Prop where
  order : w.listeners = if k.internal then [true,false] else [true]
  outer : ∃ r, CompletedLane p w events true a r ∧ r.notices = [returned] ∧
    r.state.unhandled = [] ∧ r.state.queue = []
  innerChain : if k.internal then
    ∃ r, CompletedLane p w events false b r ∧ r.notices = [] ∧
      r.state.unhandled = [] ∧ r.state.queue = []
    else project false events = []

theorem Effects.done {k name p w} (h : Effects k name p w) {a b ids}
    (order : Answers k a b ids) : Done k p w (ids.map reply) a b := by
  obtain ⟨r,outer⟩ := lane true true a
  obtain ⟨t,other⟩ := lane false true b
  refine ⟨?_,⟨r,⟨order.1,true,h.assertion,outer⟩,outer.observed⟩,?_⟩
  · rw [h.observes]
    cases k <;> rfl
  · cases scheduled : k.internal with
    | true =>
      have inner := order.2
      rw [scheduled] at inner
      exact ⟨t,⟨inner,true,h.assertion,other⟩,other.internal⟩
    | false =>
      have empty := order.2
      rw [scheduled] at empty
      exact empty

theorem CompletedLane.unique {p w events outer s left right}
    (a : CompletedLane p w events outer s left) (b : CompletedLane p w events outer s right) :
    left = right := by
  obtain ⟨_,l,hl⟩ := a.actual
  obtain ⟨_,r,hr⟩ := b.actual
  cases Option.some.inj (l.symm.trans r)
  exact hl.unique hr

end JsProof.Test262.DynamicOnce
