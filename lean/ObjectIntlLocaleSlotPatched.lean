import ObjectIntlLocaleSlotResult

/-!
The base locale is constructed before the derived class is allocated.
The derived constructor forwards both parameters, including undefined.
A lookup would expose the failing method. The direct slot path works
for arbitrary conversion hooks and therefore never runs the method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleSlot
open Values (Text)
open Locales (text)
open Options (field)
open Temporal.Target (Class grow plain prototypeObject classObject selected inherit)
open ConstructorRealm (instanceObject)
open Subclass (Memory Uses)

def root : Temporal.World Unit := ⟨TagOrder.instanceHeap,fun _ => none,0⟩
def built := grow root 3 2
def poisoned := (prototypeObject 2 8).put (field "toString") (.data (.object 9) true false true)
def installed : Memory := ((built.heap.setNode 7 poisoned).allocate Subclass.method).2
def paired := Subclass.created installed 7
def store (s t : Text) : Registry := fun id =>
  if id = 6 then some s else if id = 10 then some t else none

structure Patched (s t : Text) (x y : Slot) : Prop where
  base : Uses .locale TagOrder.base 3 2 [text s]
  first : Created s .unchanged x
  heritage : ClassDefinition.select (inherit 3 1) root.heap (.object 3) =
    some (.normal ⟨3,some 2⟩,root.heap)
  formed : Class root 3 2 8 7 built
  parent : Temporal.Target.parent installed 8 = some (.normal (some 3),installed)
  derived : Uses .locale installed 8 7 [text t,.undef]
  second : Created t .unchanged y
  firstNode : paired.node 6 = some (instanceObject 2)
  nextNode : paired.node 10 = some (instanceObject 7)
  lookup : Get plain paired 10 (field "toString") (.object 10) 2
    (.normal (.object 9),paired)
  bypassFirst : DirectRead (store x.tag y.tag) (.object 6) x.tag
  bypassNext : DirectRead (store x.tag y.tag) (.object 10) y.tag

theorem patched {s t x y} (one : construct s .unchanged = some x)
    (two : construct t .unchanged = some y) : Patched s t x y := by
  obtain ⟨_,_,_,old⟩ := Temporal.World.push_state root (prototypeObject 2 8) none
  obtain ⟨_,_,_,next⟩ := Temporal.World.push_state
    (root.push (prototypeObject 2 8) none) (classObject 3 7) none
  have growOK : Class root 3 2 8 7 built :=
    ⟨rfl,rfl,by decide,rfl,rfl,rfl,Temporal.World.append old next⟩
  exact ⟨(TagOrder.label s x.tag).allocate,created one,
    selected _ ⟨_,.own (o:=Subclass.ctor) rfl (Object.own_put _ _ _),.data⟩,
    growOK,rfl,Subclass.uses _ _ ⟨_,.own (o:=classObject 3 7) rfl (Object.own_put _ _ _),.data⟩,
    created two,rfl,rfl,
    ⟨_,.parent (o:=instanceObject 7) rfl rfl rfl
      (.own (o:=poisoned) rfl (Object.own_put _ _ _)),.data⟩,
    bypass rfl,bypass rfl⟩

def three (u : Text) := [Value.object 6,text u,.object 10]

def withArrays := (paired.allocate {prototype:=some 0}).2
def triple (u : Text) := (withArrays.allocate (ArrayCallback.Dense.buffer (some 11) (three u))).2

def planned (s t u : Text) : Option Bool := do
  let x ← construct s .unchanged
  let y ← construct t .unchanged
  let r := store x.tag y.tag
  return checked r [.object 6] [s] && checked r [.object 10] [t] &&
    checked r (three u) [s,u,t]

def Plan (s t u : Text) : Prop :=
  ∃ x y, Patched s t x y ∧
    Output (store x.tag y.tag) [.object 6] [s] ∧ Output (store x.tag y.tag) [.object 10] [t] ∧
    Output (store x.tag y.tag) (three u) [s,u,t] ∧
    ∀ call ops, invoke (store x.tag y.tag) call ops (triple u) 11 12 =
      some (Canonical.normal 11 (triple u) [s,u,t])

theorem plan {s t u} (ok : planned s t u = some true) : Plan s t u := by
  obtain ⟨x,one,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,two,e⟩ := Assign.bind_some_iff.mp rest
  have result := Option.some.inj e
  rw [Bool.and_eq_true,Bool.and_eq_true] at result
  exact ⟨x,y,patched one two,output result.1.1,output result.1.2,output result.2,
    fun call ops => (output result.2).array _ _ _ call ops rfl rfl⟩

end JsProof.Objects.Intl.LocaleSlot
