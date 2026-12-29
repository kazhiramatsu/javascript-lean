import Test262IteratorMappedCalls

/-! For two parallel maps the first helper is never the receiver of
the second method. For two chained maps it must be. Both helpers and
all of their cursor updates live in the same heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMapped
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory)
open IteratorConsumer (beginHelper Began began)
open IteratorInputs (callback)

inductive Link where
  | parallel | chained
  deriving Repr, Lean.ToExpr

def Link.receiver (b : Base) (first : ObjectId) : Link → ObjectId
  | .parallel => b.source
  | .chained => first

structure Plan where
  source : Source
  first : Action
  more : Option (Link × Action)
  deriving Repr, Lean.ToExpr

def functions (p : Plan) (b : Base) : Functions := ⟨b,p.first,p.more.map Prod.snd⟩

def context (f : Functions) := {IteratorInputs.context with hooks := innerHooks f}

structure Group where
  fns : Functions
  first : ObjectId
  second : Option ObjectId
  deriving Repr, Lean.ToExpr

def enter (p : Plan) : Option (Group × Memory) := do
  let (b,t) ← prepare initial p.source
  let f := functions p b
  let (i,u) ← beginHelper (context f) .map t b.source (.object callback)
  match p.more with
  | none => return (⟨f,i,none⟩,u)
  | some (link,_) =>
    let (j,v) ← beginHelper (context f) .map u (link.receiver b i) (.object mapperId)
    guard (decide (j ≠ i))
    return (⟨f,i,some j⟩,v)

inductive Entered (p : Plan) : Group → Memory → Prop where
  | single : Prepared initial p.source b t →
      Began (context (functions p b)) .map t b.source (.object callback) i u →
      p.more = none → Entered p ⟨functions p b,i,none⟩ u
  | pair : Prepared initial p.source b t →
      Began (context (functions p b)) .map t b.source (.object callback) i u →
      p.more = some (link,op) →
      Began (context (functions p b)) .map u (link.receiver b i) (.object mapperId) j v →
      j ≠ i → Entered p ⟨functions p b,i,some j⟩ v

theorem entered {p g h} (ok : enter p = some (g,h)) : Entered p g h := by
  unfold enter at ok
  obtain ⟨⟨b,t⟩,src,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,u⟩,first,rest⟩ := Assign.bind_some_iff.mp rest
  dsimp only at rest
  split at rest
  next shape => cases rest; exact .single (prepared src) (began first) shape
  next eq =>
    obtain ⟨⟨j,v⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,fresh,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .pair (prepared src) (began first) eq (began second) (of_decide_eq_true (guarded fresh))

end JsProof.Test262.IteratorMapped
