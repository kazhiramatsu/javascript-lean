import Test262ClassSpecialSyntax

/-!
Only the freshly allocated method identity is observable. No method
body is invoked and no asynchronous code is installed in the ordinary
function table. The same visible heap follows by projecting the
existing class grammar after declaration evaluation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSpecial
open Values Objects
open Classes

def Site.place (site : Site) (l : Layout) (h : World) : Option World := do
  let (fn,t) := h.allocate {}
  let descriptor := Descriptor.data (.object fn) true false true
  match site with
  | .proto => Classes.define t l.proto "prototype" descriptor
  | .staticCtor => Classes.define t l.ctor "constructor" descriptor
  | .privatePrototype =>
    let (.normal (),u) := Classes.install t ⟨l.ctor,l.ctor,"prototype"⟩ (.method fn) | none
    return u

def Definition.run (d : Definition) : Option World := do
  let (layout,h) ← links Classes.empty none
  let t ← d.site.place layout h
  return Grammar.bindClass d.decl layout t

def forget (h : World) : World :=
  {h with extra := {h.extra with functions := [],generators := []}}

def Placement (site : Site) (h : World) (ctor proto : Object) : Prop :=
  match site with
  | .proto => proto.own prototypeKey = some (.data (.object 2) true false true)
  | .staticCtor => ctor.own constructorKey = some (.data (.object 2) true false true)
  | .privatePrototype => findSlot h ⟨0,0,"prototype"⟩ = some (.method 2)

def Shape (site : Site) (h : World) :=
  ∃ ctor proto, h.node 0 = some ctor ∧ h.node 1 = some proto ∧ h.node 2 = some {} ∧
    ctor.own prototypeKey = some (.data (.object 1) false false false) ∧
    proto.own constructorKey = some (.data (.object 0) true false true) ∧
    Placement site h ctor proto ∧ h.extra.functions = [] ∧ h.extra.generators = []

variable {d : Definition} {h : World}

theorem projection (d : Definition) :
    d.run = (Grammar.evaluate Classes.empty d.decl).map forget := by
  obtain ⟨expr,gen,pos⟩ := d
  cases gen <;> cases pos <;> rfl

theorem shape (built : d.run = some h) : Shape d.site h := by
  obtain ⟨expr,gen,pos⟩ := d
  cases pos <;> cases built <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem allocated (d : Definition) : ∃ h, d.run = some h ∧ Shape d.site h := by
  obtain ⟨expr,gen,pos⟩ := d
  cases pos <;> exact ⟨_,rfl,shape rfl⟩

theorem evaluated (ok : d.run = some h) :
    ∃ projected, Grammar.Evaluated Classes.empty d.decl projected ∧ forget projected = h := by
  rw [projection] at ok
  cases e : Grammar.evaluate Classes.empty d.decl with
  | none => rw [e] at ok;cases ok
  | some u =>
    rw [e] at ok
    exact ⟨_,Grammar.evaluated e,Option.some.inj ok⟩

theorem Shape.distinct (ok : Shape d.site h) :
    ∃ ctor proto, h.node 0 = some ctor ∧ h.node 1 = some proto ∧
      ctor.own prototypeKey ≠ some (.data (.object 2) false false false) ∧
      proto.own constructorKey ≠ some (.data (.object 2) true false true) := by
  obtain ⟨_,_,c,p,_,locked,back,_⟩ := ok
  exact ⟨_,_,c,p,by rw [locked];decide,by rw [back];decide⟩
end JsProof.Test262.ClassSpecial
