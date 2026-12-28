import Test262ResourceSyntax

/-! Global declaration instantiation precedes the first statement.
Argument evaluation is left-to-right, before checking the internal
slot. Heap-allocated function identity and a separate symbol counter
make repeated argument evaluations distinguishable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.ResourceStack
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

structure Machine where
  heap : World
  nextSymbol : Nat := 2

def declare : List String → World → Option World
  | [],h => some h
  | name :: rest,h => do
    let t ← GlobalVar.introduce 2 h (key name)
    declare rest t

inductive Introduced (strict : Bool) : List String → World → World → Prop where
  | nil : Introduced strict [] h h
  | cons : GlobalVar.Introduced 2 strict h (key x) t →
      Introduced strict rest t u → Introduced strict (x :: rest) h u

theorem declared {names : List String} {h t : World}
    (ok : declare names h = some t) (strict : Bool) : Introduced strict names h t := by
  induction names generalizing h with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    obtain ⟨u,introVar,last⟩ := Assign.bind_some_iff.mp ok
    exact .cons (GlobalVar.introduced introVar strict) (ih last)

theorem gate {p : Prop} [Decidable p] {u : Unit} :
    (guard p : Option Unit) = some u ↔ p := by
  cases u
  by_cases yes : p
  · rw [guard,ite_eq_left yes]
    exact ⟨fun _ => yes,fun _ => rfl⟩
  · rw [guard,ite_eq_right yes]
    constructor
    · intro fail; cases fail
    · intro got; exact False.elim (yes got)

def start (p : Program) : Option Machine := do
  let k := p.family
  let h ← declare p.names (initial k)
  guard (load k h 2 k.name = some (.object 3))
  guard (load k h 3 "prototype" = some (.object 4))
  let (i,t) := Resources.create k 4 h
  return {heap := ← GlobalVar.place 2 t (key p.name) (.object i)}

structure Started (strict : Bool) (p : Program) (m : Machine) : Prop where
  steps : ∃ h i t,
    Introduced strict p.names (initial p.family) h ∧
    Reads p.family h 2 p.family.name (.object 3) ∧ Reads p.family h 3 "prototype" (.object 4) ∧
    Resources.create p.family 4 h = (i,t) ∧ h.node i = none ∧
    t.node i = some {prototype := some 4} ∧ t.extra.stacks i = some (p.family,.pending []) ∧
    GlobalVar.Placed 2 (calls p.family) strict t (key p.name) (.object i) m.heap ∧
    m.nextSymbol = 2

theorem started {p m} (ok : start p = some m) (strict : Bool) : Started strict p m := by
  obtain ⟨h,ds,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,proto,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,set,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨free,node,slot,_⟩ := Resources.allocated h p.family 4 []
  exact ⟨h,_,_,declared ds strict,load_iff.mp (gate.mp c),load_iff.mp (gate.mp proto),rfl,
    free,node,slot,GlobalVar.placed _ set strict,rfl⟩

def scalar (k : Family) (m : Machine) : Scalar → Option (V × Machine)
  | .literal v => some (v,m)
  | .variableRef x => do
    guard ((← m.heap.node 2).own (key x) != none)
    return (← load k m.heap 2 x,m)
  | .symbol => do
    guard (load k m.heap 2 "Symbol" = some (.object 19))
    return (.symbol m.nextSymbol,{m with nextSymbol := m.nextSymbol+1})
  | .arrow a =>
    let (i,t) := makeFunction a m.heap
    some (.object i,{m with heap := t})

def argument (k : Family) (m : Machine) : Arg → Option (V × Machine)
  | .scalar a => scalar k m a
  | .empty =>
    let (i,t) := m.heap.allocate plain
    some (.object i,{m with heap := t})
  | .resource s a => do
    let (i,t) := m.heap.allocate plain
    guard (load k t 2 "Symbol" = some (.object 19))
    guard (load k t 19 (disposeSymbol s) = some (.symbol (marker s)))
    let (v,u) ← scalar k {m with heap := t} a
    let o := plain.put (.symbol (marker s)) (.fresh v)
    return (.object i,{u with heap := u.heap.setNode i o})

def arguments (k : Family) (m : Machine) : Method → Option (Option Resources.Request × Machine)
  | .move | .dispose => some (none,m)
  | .adopt a b => do
    let (v,t) ← argument k m a
    let (fn,u) ← argument k t b
    return (some (.adopt v fn),u)
  | .use a => do
    let (v,t) ← argument k m a
    return (some (.use v),t)
  | .defer b => do
    let (fn,t) ← argument k m b
    return (some (.defer fn),t)

theorem adopt_order {k m a b answer} :
    arguments k m (.adopt a b) = some answer ↔
    ∃ v t fn u, argument k m a = some (v,t) ∧ argument k t b = some (fn,u) ∧
      answer = (some (.adopt v fn),u) := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨fn,u⟩,two,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨v,t,fn,u,one,two,(Option.some.inj last).symm⟩
  · rintro ⟨v,t,fn,u,one,two,rfl⟩
    simp only [arguments,one,two,Option.bind_eq_bind,Option.bind_some]
    rfl

end JsProof.Test262.ResourceStack
