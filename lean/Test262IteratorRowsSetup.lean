import Test262IteratorRows

/-! Class and array preparation, before the outer loop. The first
form reuses two empty iterators. The second retains an ordinary
result object in the lexical scope of the next method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorResultCopy
open Objects Values
open IteratorTrace (Memory root)
open IteratorRows (initial)
open IteratorLazy (declare Declared declared create Created created methods Methods prepared)
open IteratorResult (valueKey doneKey)
open GeneratorMeta (key)

structure Literal where
  done : Bool
  value : Datum
  tag : Datum
  deriving Repr, Lean.ToExpr

def extra := key "testProperty"

def Literal.object (x : Literal) : Object := {prototype := some root,properties :=
  [(doneKey,.fresh (IteratorClosure.on x.done)),(valueKey,.fresh (.primitive x.value)),
   (extra,.fresh (.primitive x.tag))]}

inductive Source where
  | empty (expect : IteratorFrom.ObjectResult)
  | repeated (x : Literal) (same : Bool) (tag : Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Source
  methods : List IteratorPlan.Apply
  deriving Repr, Lean.ToExpr

inductive Context where
  | empty (cls i arr : ObjectId)
  | repeated (cls answer : ObjectId)
  deriving Lean.ToExpr

def setup (p : Program) : Option (Context × Memory) := do
  match p.source with
  | .empty _ =>
    let (cls,t) ← declare initial none
    let (i,u) ← create t cls none
    let (a,v) ← IteratorRealms.values u []
    return (.empty cls i a,← methods v p.methods)
  | .repeated x _ _ =>
    let (j,t) := initial.allocate x.object
    let (cls,u) ← declare t none
    return (.repeated cls j,← methods u p.methods)

inductive Prepared (p : Program) : Context → Memory → Prop where
  | empty : p.source = .empty expect → Declared initial none cls t →
      Created t cls none i u → IteratorRealms.Source u [] a v → Methods v p.methods h →
      Prepared p (.empty cls i a) h
  | repeated : p.source = .repeated x same tag → initial.allocate x.object = (j,t) →
      initial.node j = none → t.node j = some x.object → Declared t none cls u →
      Methods u p.methods h → Prepared p (.repeated cls j) h

theorem setup_ok {p c h} (ok : setup p = some (c,h)) : Prepared p c h := by
  unfold setup at ok
  cases s : p.source with
  | empty expect =>
    rw [s] at ok
    obtain ⟨⟨cls,t⟩,d,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨i,u⟩,made,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨a,v⟩,arr,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨w,grid,eq⟩ := Assign.bind_some_iff.mp more
    cases eq
    exact .empty s (declared d) (created made) (IteratorRealms.source arr) (prepared grid)
  | repeated x same tag =>
    rw [s] at ok
    obtain ⟨⟨cls,u⟩,d,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨w,grid,eq⟩ := Assign.bind_some_iff.mp more
    cases eq
    exact .repeated s rfl (initial.allocate_fresh x.object) (initial.node_allocate x.object)
      (declared d) (prepared grid)

end JsProof.Test262.IteratorResultCopy
