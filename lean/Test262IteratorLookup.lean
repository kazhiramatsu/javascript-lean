import Test262StringIteratorRealm

/-! Ordinary property lookup for a computed well-known symbol and
its method. Preserve the receiver when borrowing String's iterator. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLookup
open Objects
open StringScripts (World getter)
open StringMethodLoan (Site Resolved)
open PrimitiveHome (key)
open StringMutation (read read_iff)
open StringIteration (iterator call)

def constant (h : World) (c : Symbols.Constant) : Option World := do
  let (.object i,t) ← read h 36 (key "Symbol") | none
  let (v,u) ← read t i (key c.name)
  if v = .symbol c.id then return u else none

def Constant (h : World) (c : Symbols.Constant) (u : World) :=
  ∃ i t, Get getter h 36 (key "Symbol") (.object 36) 3 (.normal (.object i),t) ∧
    Get getter t i (key c.name) (.object i) 3 (.normal (.symbol c.id),u)

theorem constant_read (ok : constant h c = some u) : Constant h c u := by
  obtain ⟨⟨x,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases x with
  | primitive | symbol => cases rest
  | object i =>
    obtain ⟨⟨v,w⟩,second,finish⟩ := Assign.bind_some_iff.mp rest
    change (if v = .symbol c.id then some w else none) = some u at finish
    split at finish
    next yes =>
      subst v
      cases finish
      exact ⟨i,t,read_iff.mp first,read_iff.mp second⟩
    next => cases finish

def find (h : World) (v : Objects.Value) : Option World := do
  let t ← constant h .iterator
  StringTrim.locate iterator t v

def Found (h : World) (v : Objects.Value) (u : World) :=
  ∃ t, Constant h .iterator t ∧ Resolved iterator t v u

theorem found (ok : find h v = some u) : Found h v u := by
  obtain ⟨t,first,last⟩ := Assign.bind_some_iff.mp ok
  exact ⟨t,constant_read first,StringTrim.located last⟩

def borrow (h : World) : Option World := do
  let (.object 13,t) ← StringMutation.reference h .prototype | none
  let u ← find t (.object 13)
  StringTrim.locate call u iterator.value

def Borrowed (h w : World) :=
  ∃ i a t u, Get getter h 36 (key "String") (.object 36) 3 (.normal (.object i),a) ∧
    Get getter a i (key "prototype") (.object i) 3 (.normal (.object 13),t) ∧
    Found t (.object 13) u ∧ Resolved call u iterator.value w

theorem borrowed (ok : borrow h = some w) : Borrowed h w := by
  obtain ⟨⟨v,t⟩,ref,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next _ eq =>
    cases eq
    obtain ⟨i,a,left,right⟩ := StringMutation.prototype_reads ref
    obtain ⟨u,read,invoke⟩ := Assign.bind_some_iff.mp rest
    exact ⟨i,a,t,u,left,right,found read,StringTrim.located invoke⟩
  next => cases rest

theorem original : Borrowed StringIteration.initial StringIteration.initial := borrowed rfl

end JsProof.Test262.IteratorLookup
