import Test262StringVisitHistory

/-! The literal has its own identity before the first property value
is evaluated. The optional constructor first receives an ordinary
prototype, then a successful [[Set]] replaces it. The new object's
actual prototype is checked through GetPrototypeFromConstructor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringVisit
open Objects
open Objects.Strings
open StringScripts (getter proto World)
open StringCalls (remember)
open StringFactory (keys)

structure Field where
  key : Key
  action : Closure
  deriving Lean.ToExpr

structure Frame where
  heap : World
  methods : Registry

def install (mode : Member.Mode) (i : ObjectId) (x : Frame) : List Field → Option Frame
  | [] => some x
  | p :: rest => do
    let (fn,t) := x.heap.allocate {}
    let u ← Member.write getter t i p.key (.object fn) mode
    install mode i ⟨u,(fn,p.action) :: x.methods⟩ rest

inductive Installed (mode : Member.Mode) (i : ObjectId) :
    Frame → List Field → Frame → Prop where
  | done : Installed mode i x [] x
  | step {x : Frame} {p : Field} :
      x.heap.allocate {} = (fn,t) → x.heap.node fn = none →
      Member.Wrote getter t i p.key (.object fn) mode u →
      Installed mode i ⟨u,(fn,p.action) :: x.methods⟩ rest final →
      Installed mode i x (p :: rest) final

theorem installed (ok : install mode i x fields = some t) : Installed mode i x fields t := by
  induction fields generalizing x with
  | nil => cases ok;exact .done
  | cons p fields ih =>
    obtain ⟨u,write,rest⟩ := Assign.bind_some_iff.mp ok
    exact .step rfl (x.heap.allocate_fresh {}) (Member.write_iff.mp write) (ih rest)

structure Child where
  fnName : String
  localName : String
  own : List Field
  deriving Lean.ToExpr

def construct (c : Child) (parent : ObjectId) (h : World) : Option (ObjectId × World) := do
  let (fn,_,r) := Factory.declare keys 0 h
  let w := remember c.fnName (.object fn) r
  let t ← Member.write getter w fn keys.prototype (.object parent) .assignment
  let (q,u) ← Factory.read getter keys t fn
  if q = parent then
    let (i,v) := u.allocate (Factory.instanceNode q)
    return (i,remember c.localName (.object i) v)
  else none

def Constructed (c : Child) (parent : ObjectId) (h : World) (i : ObjectId) (out : World) :=
  ∃ fn old r w t u v, Factory.declare keys 0 h = (fn,old,r) ∧
    Factory.Read getter keys r fn old r ∧
    w = remember c.fnName (.object fn) r ∧
    Member.Wrote getter w fn keys.prototype (.object parent) .assignment t ∧
    Factory.Read getter keys t fn parent u ∧
    u.allocate (Factory.instanceNode parent) = (i,v) ∧
    Factory.Entered getter keys t fn i v ∧
    v.node i = some (Factory.instanceNode parent) ∧
    out = remember c.localName (.object i) v

theorem constructed (ok : construct c parent h = some (i,out)) :
    Constructed c parent h i out := by
  unfold construct at ok
  cases eq : Factory.declare keys 0 h with
  | mk fn tail =>
    obtain ⟨old,r⟩ := tail
    rw [eq] at ok
    obtain ⟨t,put,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨q,u⟩,hit,done⟩ := Assign.bind_some_iff.mp rest
    dsimp only at done
    split at done
    next same =>
      subst q; cases done
      have found := Factory.read_iff.mp hit
      have entered : Factory.Entered getter keys t fn _ _ :=
        ⟨parent,u,found,rfl,u.allocate_fresh (Factory.instanceNode parent),u.node_allocate _⟩
      exact ⟨fn,old,r,_,t,u,_,eq,Factory.initial eq _,rfl,Member.write_iff.mp put,
        found,rfl,entered,u.node_allocate _,rfl⟩
    next => cases done

end JsProof.Test262.StringVisit
