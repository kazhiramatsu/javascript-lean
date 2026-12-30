import Test262DerivedThisInvoke

/-!
Top-level Base and local C constructors. Objects from separate IIFEs cannot be compared. Their local heaps can be projected independently. In the three surviving global Object subclasses, class and instance identities remain separate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DerivedThis
open JsProof.Objects
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open TargetSuper (Why fresh origin Build)
open TopLevel (varProperty)
open CallTarget (global root initial read)

namespace Access

def base := fresh origin "Base" 0 initial
def localClass := fresh ⟨7,some 6⟩ "C" 0 base
def localSite : Site := ⟨9,7,TargetSuper.build TargetSuper.noBody,missing⟩
def before : TargetSuper.State := ⟨localClass,none⟩
def one := (localClass.allocate (FunctionNew.Base.fresh 0 (.object 8))).2
def two := (one.allocate (FunctionNew.Base.fresh 0 (.object 8))).2
def inner : TargetSuper.State := ⟨one,some 10⟩

def Failed (xs : List Argument) :=
  Invoked localSite xs before (.stopped .arguments .uninitialized,before)

def Cases :=
  TargetSuper.extendsFrom base 7 6 ∧ TargetSuper.extendsFrom localClass 9 8 ∧
  Invoked localSite [] before (.normal 10,inner) ∧
  Failed [.field] ∧ Failed [.self] ∧
  argument localSite .method before = (.error .uninitialized,before) ∧
  Failed [.method] ∧
  argument localSite .nested before = (.ok (.object 10),inner) ∧
  Invoked localSite [.nested] before (.stopped .bindThis .duplicate,⟨two,some 10⟩) ∧
  Failed [.number 1,.number 2,.prototype] ∧
  Invoked localSite [.number 1,.number 2] before (.normal 10,inner) ∧
  (JsProof.Values.Datum.number (.ofNat 1)).truth = true ∧
  two.node 10 = some (FunctionNew.Base.fresh 0 (.object 8)) ∧
  two.node 11 = some (FunctionNew.Base.fresh 0 (.object 8))

theorem cases_ok : Cases :=
  ⟨TargetSuper.heritage rfl,TargetSuper.heritage rfl,
    run_iff.mp rfl,run_iff.mp rfl,run_iff.mp rfl,rfl,run_iff.mp rfl,rfl,
    duplicate (vs:=[.object 10]) (t:=inner) (freshId:=11) rfl rfl rfl rfl,
    run_iff.mp rfl,run_iff.mp rfl,rfl,rfl,rfl⟩

/-- For Object called as super with a distinct newTarget, allocation
uses that newTarget's prototype. No own initialization is needed. -/
def extendsObject (h : Store) (name : String) := fresh ⟨2,some 0⟩ name 0 h
def site (fn : ObjectId) : Site := ⟨fn,2,TargetSuper.build TargetSuper.noBody,missing⟩
def instanceOf (h : Store) (p : ObjectId) := (h.allocate (FunctionNew.Base.fresh 0 (.object p))).2
def c1 := extendsObject base "C1"
def a := instanceOf c1 8
def c2 := extendsObject a "C2"
def b := instanceOf c2 11
def c3 := extendsObject b "C3"
def c := instanceOf c3 14

def Built (h : Store) (p : ObjectId) :=
  let id := p+2
  let t := instanceOf h p
  p+1 ≠ 2 ∧ TargetSuper.extendsFrom h (p+1) p ∧
  h.node id = none ∧ Invoked (site (p+1)) [] ⟨h,none⟩ (.normal id,⟨t,some id⟩) ∧
  t.node id = some (FunctionNew.Base.fresh 0 (.object p))

def ObjectsDone (strict : Bool) :=
  TargetSuper.extendsFrom base 2 0 ∧ Built c1 8 ∧ Built c2 11 ∧ Built c3 14 ∧
  c.node 16 = some (FunctionNew.Base.fresh 0 (.object 14)) ∧
  ∃ e, TargetSuper.lexically strict root [("Base",7),("C1",9),("C2",12),("C3",15)] = some e ∧
    e.read (.script strict) (key "Base") = some (.object 7) ∧
    e.read (.script strict) (key "C1") = some (.object 9) ∧
    e.read (.script strict) (key "C2") = some (.object 12) ∧
    e.read (.script strict) (key "C3") = some (.object 15)

theorem object_cases (strict : Bool) : ObjectsDone strict :=
  ⟨TargetSuper.heritage rfl,
    ⟨by decide,TargetSuper.heritage rfl,rfl,run_iff.mp rfl,rfl⟩,
    ⟨by decide,TargetSuper.heritage rfl,rfl,run_iff.mp rfl,rfl⟩,
    ⟨by decide,TargetSuper.heritage rfl,rfl,run_iff.mp rfl,rfl⟩,
    rfl,_,rfl,rfl,rfl,rfl,rfl⟩

end Access

/-- Each independently caught built-in exception is projected into a
fresh realm-shaped view. Only the prototype and constructor identity
are observed. An unsupported operation cannot satisfy this gate. -/
def asReference : Why → Bool
  | .duplicate | .uninitialized => true
  | .invalid | .outside => false

def errors : GeneratorMeta.World :=
  let errorProto : Object := {prototype := some 0,properties := [GeneratorMeta.hidden "constructor" (.object 5) true]}
  let errorCtor := GeneratorMeta.fn 1 "Error" 1 [GeneratorMeta.link 4 false]
  let proto : Object := {prototype := some 4,properties := [GeneratorMeta.hidden "constructor" (.object 7) true]}
  let base := ((FunctionNew.start.allocate errorProto).2.allocate errorCtor).2
  let h := (base.allocate proto).2
  let fn := GeneratorMeta.fn 5 "ReferenceError" 1 [GeneratorMeta.link 6 false]
  let ex : Object := {prototype := some 6}
  {helpers := .plain,heap := ((h.allocate fn).2.allocate ex).2,slots := [(7,.ctor),(8,.plain)]}

theorem reference_iff (e : Why) :
    asReference e = true ↔ (e = .duplicate ∨ e = .uninitialized) ∧
      Get deny errors.heap 8 (key "constructor") (.object 8) 2 (.normal (.object 7),errors.heap) ∧
      errors.instanceTest (.object 8) 7 = some true := by
  cases e with
  | duplicate => exact ⟨fun _ => ⟨.inl rfl,get_iff.mpr rfl,rfl⟩,fun _ => rfl⟩
  | uninitialized => exact ⟨fun _ => ⟨.inr rfl,get_iff.mpr rfl,rfl⟩,fun _ => rfl⟩
  | invalid | outside =>
    constructor
    · intro h; cases h
    · intro h; rcases h.1 with h|h <;> cases h

end JsProof.Test262.DerivedThis
