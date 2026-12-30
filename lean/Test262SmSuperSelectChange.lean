import Test262SmSuperSelectRead

/-!
The same method and same receiver consult the current prototype twice. Installing a stand-in changes the super base for the second invocation while ordinary method and constructor lookup are unaffected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSelect
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

namespace Reparent
open SmSuperHome (start putMethod Creates creates construct Constructed)
open SmSuperDelete.Named (literal Literal)

def initial := TargetSuper.fresh TargetSuper.origin "base" 0 start
def root0 := TargetSuper.proto (some 0) 12
def root := putMethod root0 "test" 13
def test := fn 1 "test" 0
def base := stack start [root,TargetSuper.constructor "base" 0 1 11,test]
def standin := stack base [literal "test" 15,test]
def decl := TargetSuper.fresh ⟨12,some 11⟩ "derived" 0 standin
def home0 := TargetSuper.proto (some 11) 17
def home := putMethod home0 "test" 18
def ready := stack standin [home,TargetSuper.constructor "derived" 0 12 16,test]
def active := enter ready 16
def changed := active.setNode 16 {home with prototype:=some 14}

def invoke (x y : Bool) (h : Store) (f recv : V) : Option (Outcome Unit V) :=
  match f,recv with
  | .object 13,.object 19 => some (.normal (flag x),h)
  | .object 15,.object 19 => some (.normal (flag y),h)
  | _,_ => none

def call (x y : Bool) :=
  SuperRef.call hooks 16 (constant (.object 19)) (constant (str "test")) (invoke x y)

structure Shape : Prop where
  before : Creates initial 11 root0 "test" 0 base
  other : Literal base standin 14 "test" 0
  declared : SmSuperSpread.Defined 12 standin "derived" 0 decl
  after_ : Creates decl 16 home0 "test" 0 ready
  constructed : Constructed 12 17 ready active
  begins : Finds active 19 "test" 18 2
  old : SuperRef.resolve 16 (constant (.object 19)) (constant (str "test")) active =
    some (.normal (SmSuperHome.raw 11 "test" (.object 19)),active)
  prototype : Finds active 17 "prototype" 16 1
  changedBase : SmSuperDispatch.Changed active 16 (some 14) changed
  current : SuperRef.resolve 16 (constant (.object 19)) (constant (str "test")) changed =
    some (.normal (SmSuperHome.raw 14 "test" (.object 19)),changed)
  methodUnchanged : Finds changed 19 "test" 18 2
  staticUnchanged : changed.node 17 = some (TargetSuper.constructor "derived" 0 12 16)

theorem shape : Shape :=
  ⟨creates rfl rfl rfl rfl,SmSuperDelete.Named.creates _ _ _,⟨rfl,rfl⟩,creates rfl rfl rfl rfl,
    SmSuperHome.construct (name:="derived") (proto:=16) rfl rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,
    SmSuperDispatch.update_iff.mp rfl,rfl,get_iff.mpr rfl,rfl⟩

def approved (x y a b : Bool) :=
  HarnessSelf.equal (flag x) (flag a) && HarnessSelf.equal (flag y) (flag b)

def Runs (x y a b : Bool) := Shape ∧
  call x y active = some (.normal (flag a),active) ∧
  call x y changed = some (.normal (flag b),changed)

theorem select (x y : Bool) :
    call x y active = some (.normal (flag x),active) ∧
    call x y changed = some (.normal (flag y),changed) :=
  ⟨rfl,rfl⟩

theorem approved_iff {x y a b} : approved x y a b = true ↔ Runs x y a b := by
  rw [approved,Bool.and_eq_true,HarnessSelf.same_iff,HarnessSelf.same_iff,
    Runs,(select x y).1,(select x y).2]
  constructor
  · rintro ⟨l,r⟩
    rw [l,r]
    exact ⟨shape,rfl,rfl⟩
  · rintro ⟨_,l,r⟩
    cases l;cases r
    exact ⟨rfl,rfl⟩

end Reparent

end JsProof.Test262.SmSuperSelect
