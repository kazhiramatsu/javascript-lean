import Test262SmSuperSequenceRealm

/-!
A computed key runs before the super base is selected. A call reads its method before evaluating its argument. Passing an arrow does not run its body. Both postfix increments update the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSequence
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open SmSuperHome (Creates creates putMethod)
open SmSuperDispatch (Changed update_iff number)

def missing := sever seeded
def recovered := SmSuperAbsent.after missing
def first := restore recovered

structure Element (n : Nat) : Prop where
  applyMethod : called seeded "testElem" 16
  keyEffect : Ruined seeded n missing
  pending : SuperRef.resolve 14 self (ruin n) seeded =
    some (.normal ⟨.primitive .null,num n,recv⟩,missing)
  abrupt : SuperRef.evaluate hooks 14 self (ruin n) seeded = some (.typeError,missing)
  caught : SmSuperAbsent.Caught true missing
  reset : Reset recovered first
  restored : first.node 14 = some home
  untouched : got first "methodCalled" (num 0)

theorem element (n : Nat) : Element n :=
  ⟨get_iff.mpr rfl,⟨get_iff.mpr rfl,update_iff.mp rfl,rfl⟩,rfl,rfl,SmSuperAbsent.caught true rfl,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl,update_iff.mp rfl⟩,rfl,get_iff.mpr rfl⟩

def increment :=
  Update.Property.actions SmSuperUpdate.arithmetic SmSuperUpdate.sum hooks true self
    (constant (str "methodCalled"))
def post : Update.Operation := ⟨.inc,.after⟩

def execute (h : Store) (f actual : V) (_arg : V) : Option (Outcome Unit V) :=
  match f,actual with
  | .object 13,.object 23 =>
    Objects.Compound.chain (Update.run increment post h) fun _ u => some (.normal .undef,u)
  | _,_ => none

def applyMethod (arg : Expression Unit) := SuperRef.call hooks 14 self (constant (str "method"))
  fun h f actual => Objects.Compound.chain (arg h) fun v t => execute t f actual v

theorem turn {h t : Store} {old new : V}
    (read : increment.read h (recv,str "methodCalled") = some (.normal ((recv,countKey),old),h))
    (converted : Objects.Compound.Converted increment.arithmetic .sub h old (.normal old,h))
    (sum : Update.adjust increment.sum .inc old = some new)
    (write : increment.write h (recv,countKey) new = some (.normal (),t)) :
    Update.Executes increment post h (.normal old,t) :=
  Update.normal_iff.mpr ⟨_,h,_,_,h,_,h,_,rfl,read,converted,sum,write,rfl⟩

theorem calledWith {h s t : Store} {x old : V} {arg : Expression Unit}
    (selected : SmSuperHome.Dispatch h 14 11 "method" 13 recv)
    (value : arg h = some (.normal x,s))
    (actual : Update.Executes increment post s (.normal old,t)) :
    applyMethod arg h = some (.normal .undef,t) := by
  unfold applyMethod self
  rw [SmSuperHome.Dispatch.call selected]
  change Objects.Compound.chain (arg h) _ = _
  rw [value]
  change Objects.Compound.chain (Update.run increment post s) _ = _
  rw [Update.run_iff.mpr actual]
  rfl

def broken := sever first
def plusOne := broken.setNode 23 (counted 1)
def second := restore plusOne

structure FirstCall (n : Nat) : Prop where
  fn : called first "testProp" 17
  captured : SmSuperHome.Dispatch first 14 11 "method" 13 recv
  argument : Ruined first n broken
  noSecondLookup : SuperRef.evaluate hooks 14 self (constant (str "method")) broken =
    some (.typeError,broken)
  body : Update.Executes increment post broken (.normal (num 0),plusOne)
  run : applyMethod (ruin n) first = some (.normal .undef,plusOne)
  counter : got plusOne "methodCalled" (num 1)
  reset : Reset plusOne second

set_option maxHeartbeats 1800000 in
theorem firstRun (n : Nat) : FirstCall n := by
  have d : SmSuperHome.Dispatch first 14 11 "method" 13 recv :=
    SmSuperHome.dispatch (o:=home) (a:=root) rfl rfl rfl rfl _
  have op : Update.Executes increment post broken (.normal (num 0),plusOne) :=
    turn (new:=num 1) rfl (Objects.Compound.convert_iff.mp rfl) (by decide +kernel) rfl
  exact ⟨get_iff.mpr rfl,SmSuperHome.dispatch (o:=home) (a:=root) rfl rfl rfl rfl _,
    ⟨get_iff.mpr rfl,update_iff.mp rfl,rfl⟩,rfl,op,calledWith (x:=num n) d rfl op,get_iff.mpr rfl,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl,update_iff.mp rfl⟩⟩

-- The arrow here is an argument value, not an IIFE.
def arrow := fn 1 "" 0
def passArrow : Expression Unit := fun h =>
  some (.normal (.object h.nodes.length),(h.allocate arrow).2)
def passed := (second.allocate arrow).2
def plusTwo := passed.setNode 23 (counted 2)

structure SecondCall : Prop where
  fn : called second "testPropCallDeleted" 18
  captured : SmSuperHome.Dispatch second 14 11 "method" 13 recv
  argument : passArrow second = some (.normal (.object 25),passed)
  body : Update.Executes increment post passed (.normal (num 1),plusTwo)
  run : applyMethod passArrow second = some (.normal .undef,plusTwo)
  retained : plusTwo.node 11 = some root
  readable : Finds plusTwo 11 "method" 13 1
  ifCalled : Deletion.Removed plusTwo 11 (key "method")
    (.normal true,plusTwo.setNode 11 (root.erase (key "method")))
  counter : got plusTwo "methodCalled" (num 2)

set_option maxHeartbeats 1800000 in
theorem secondRun : SecondCall := by
  have d : SmSuperHome.Dispatch second 14 11 "method" 13 recv :=
    SmSuperHome.dispatch (o:=home) (a:=root) rfl rfl rfl rfl _
  have op : Update.Executes increment post passed (.normal (num 1),plusTwo) :=
    turn (new:=num 2) rfl (Objects.Compound.convert_iff.mp rfl) (by decide +kernel) rfl
  exact ⟨get_iff.mpr rfl,SmSuperHome.dispatch (o:=home) (a:=root) rfl rfl rfl rfl _,
    rfl,op,calledWith (x:=.object 25) d rfl op,rfl,get_iff.mpr rfl,Deletion.remove_iff.mp rfl,get_iff.mpr rfl⟩

end JsProof.Test262.SmSuperSequence
