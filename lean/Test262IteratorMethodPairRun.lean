import Test262IteratorMethodPairSource

/-! Two helper objects and one underlying iterator. Each request uses
the selected helper's own callback and cursor. Both helpers share the
source identity and the mutable field stored on that source. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMethodPair
open Objects
open IteratorTrace (Memory Cell)
open IteratorGuest (Bound hooks loop Each each)
open IteratorRows (start started Started)
open IteratorConsumer (resume resumed Resumed)
open IteratorRows.Grid (Actions Relation)
open GeneratorMeta (guarded)

inductive Which where
  | left | right
  deriving Repr, Lean.ToExpr

structure Request where
  which : Which
  goal : IteratorFrom.ObjectResult
  deriving Repr, Lean.ToExpr

structure Program where
  counter : Nat
  methods : List IteratorPlan.Apply
  requests : List Request
  deriving Repr, Lean.ToExpr

structure Handles where
  source : ObjectId
  left : Bound × ObjectId
  right : Bound × ObjectId

def Handles.pick (x : Handles) : Which → Bound × ObjectId
  | .left => x.left
  | .right => x.right

def advance (x : Handles) (q : Request) (h : Memory) : Option Memory := do
  let (b,j) := x.pick q.which
  let (.normal (.object k),t) ← resume (hooks (ops x.source) b) h j .next [] | none
  let out := unwrap t [.object k]
  guard (IteratorLive.expect (.fields q.goal) out)
  return out.2

def Advanced (x : Handles) (q : Request) (h u : Memory) :=
  ∃ b j k, x.pick q.which = (b,j) ∧
    Resumed (hooks (ops x.source) b) h j .next (.normal (.object k),u) ∧
    unwrap u [.object k] = (.normal (.object k),u) ∧
    IteratorLive.Expected (.fields q.goal) (.normal (.object k),u)

theorem advanced {x q h u} (ok : advance x q h = some u) : Advanced x q h u := by
  unfold advance at ok
  cases picked : x.pick q.which with
  | mk b j =>
    rw [picked] at ok
    obtain ⟨⟨tag,t⟩,ran,more⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal v =>
      cases v with
      | object k =>
        obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp more
        cases eq
        exact ⟨b,j,k,picked,resumed ran,unwrap_one _ _,IteratorLive.expected (guarded valid)⟩
      | _ => cases more
    | _ => cases more

def trial (p : Program) : Actions := fun cls a b h => do
  let (i,t) ← create cls p.counter h
  let (left,j,u) ← start (ops i) t i a
  let (right,k,v) ← start (ops i) u i b
  guard (decide (j ≠ k))
  loop (advance ⟨i,(left,j),(right,k)⟩) p.requests v

def Tried (p : Program) : Relation := fun cls a b h out =>
  ∃ i t left j u right k v, Created cls p.counter h i t ∧
    Started (ops i) t i a left j u ∧ Started (ops i) u i b right k v ∧
    j ≠ k ∧ Each (Advanced ⟨i,(left,j),(right,k)⟩) p.requests v out

theorem tried {p cls a b h out} (ok : trial p cls a b h = some out) :
    Tried p cls a b h out := by
  obtain ⟨⟨i,t⟩,fromClass,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨left,j,u⟩,first,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨right,k,v⟩,second,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,distinct,done⟩ := Assign.bind_some_iff.mp more
  exact ⟨i,t,left,j,u,right,k,v,created fromClass,started first,started second,
    of_decide_eq_true (guarded distinct),each advanced done⟩

def check (p : Program) := (IteratorRows.Grid.execute origin p.methods (trial p)).isSome
def Verified (p : Program) := IteratorRows.Grid.Verified origin p.methods (Tried p)
def propose (p : Program) := IteratorRows.Grid.propose origin p.methods (trial p)

theorem verified {p} (ok : check p = true) : Verified p :=
  IteratorRows.Grid.verified (actions := trial p) (R := Tried p) tried ok

end JsProof.Test262.IteratorMethodPair
