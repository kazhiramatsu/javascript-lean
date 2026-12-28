import Test262ClassBoundBind

/-!
Direct new on the bound class prepends arguments, replaces newTarget
and allocates through the derived prototype. Super binds the fresh
receiver after both base writes and before the identity assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ClassDefault (Machine argument Class Term)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

def boundClass (s : State) (b : Binding) (args : List V) :=
  Class.bound b.id (target s b args) b.fixedArgs

def Writes (s : State) (args : List V) (id : ObjectId) (h : World) :=
  ∃ proto t u, Get plain.calls s.env.heap s.child.ctor (key "prototype") (.object s.child.ctor)
    s.env.heap.nodes.length (.normal (.object proto),t) ∧ id = t.nodes.length ∧
    let a := (t.allocate {prototype := some proto}).2
    Objects.Set plain.calls a id (key "x") (argument args) (.object id) a.nodes.length
      (.normal true,u) ∧
    Objects.Set plain.calls u id (key "y") (argument args.tail) (.object id) u.nodes.length
      (.normal true,h)

def Forwarded (s : State) (b : Binding) (args : List V) (id : ObjectId) (h : World) :=
  let vs := b.fixedArgs ++ args
  SuperCall.Evaluates (ClassDefault.explicit s.child.ctor s.parent.ctor
    (ClassDefault.base .pair) (.literal (fields vs)) vs) s.child.ctor
    {heap := s.env.heap} (.normal id,⟨h,some id⟩) ∧ Writes s vs id h

def create (p : Program) (s : State) (x fn : String) (args : List V) : Option State := do
  let b ← lookup s fn
  let (id,h) ← (boundClass s b args).build s.env.heap args b.id
  let original ← ClassDefault.objectId h p.object
  guard (decide (original = b.receiver ∧ id ≠ original))
  let env ← ClassDefault.save s.env id h (some x)
  return {s with env,results := x::s.results}

def Created (p : Program) (s t : State) (x fn : String) (args : List V) :=
  ∃ b id h env, lookup s fn = some b ∧
    ClassDefault.Creates s.env.heap (boundClass s b args) args b.id id h ∧
    Forwarded s b args id h ∧ ClassDefault.objectId h p.object = some b.receiver ∧
    id ≠ b.receiver ∧ ClassDefault.save s.env id h (some x) = some env ∧
    t = {s with env,results := x::s.results}

variable {p : Program} {s t : State} {x fn : String} {b : Binding}
  {args : List V} {id : ObjectId} {h : World}

theorem fields_written (ok : ClassDefault.Built .pair s.env.heap (fields args)
    s.child.ctor id h) : Writes s args id h := by
  obtain ⟨_,_,read,body⟩ := ok
  obtain ⟨_,first,more⟩ := unpack body
  obtain ⟨_,second,done⟩ := unpack more
  cases done
  exact ⟨_,_,_,read,rfl,ClassDefault.field_iff.mp first,ClassDefault.field_iff.mp second⟩

theorem forwarded (ok : ClassDefault.Creates s.env.heap (boundClass s b args) args b.id id h) :
    Forwarded s b args id h := by
  have actual := ClassDefault.direct_bound ok
  have delivered : ClassDefault.Delivered s.child.ctor s.parent.ctor (ClassDefault.base .pair)
    (.literal (fields (b.fixedArgs ++ args))) s.env.heap (b.fixedArgs ++ args) s.child.ctor id h :=
    ClassDefault.delivered_iff.mp (ClassDefault.creates_iff.mpr actual)
  refine ⟨ClassDefault.explicit_normal.mpr ⟨_,delivered,rfl⟩,?_⟩
  obtain ⟨_,_,values,base⟩ := delivered
  cases values
  exact fields_written (ClassDefault.built_iff.mp base)

theorem created (ok : create p s x fn args = some t) : Created p s t x fn args := by
  obtain ⟨_,bound,more⟩ := unpack ok
  obtain ⟨⟨_,_⟩,made,more⟩ := unpack more
  obtain ⟨_,receiver,more⟩ := unpack more
  obtain ⟨_,eq,more⟩ := unpack more
  obtain ⟨_,saved,done⟩ := unpack more
  obtain ⟨rfl,ne⟩ := of_decide_eq_true (guarded eq)
  cases done
  have build := ClassDefault.creates_iff.mp made
  exact ⟨_,_,_,_,bound,build,forwarded build,receiver,ne,saved,rfl⟩
end JsProof.Test262.ClassBound
