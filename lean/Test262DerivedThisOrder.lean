import Test262DerivedThisInvoke

/-!
Keep a single heap across nested and repeated attempts. Counts are global var data properties. Each parent construction allocates even when rebinding fails. Only the very first receiver remains in the derived this slot.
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

namespace Order

def baseCount := key "baseCalled"
def fCount := key "fCalled"
def f := key "f"
def withF := (FunctionNew.ordinary initial "f" 0).2
def fGlobal := root.put f (varProperty (.object 7))
def bindF := withF.setNode global fGlobal
def reserveBase := fGlobal.put baseCount (varProperty .undef)
def declared := reserveBase.put fCount (varProperty .undef)
def initBase := declared.put baseCount (varProperty (num 0))
def counts (b x : Nat) := (fGlobal.put baseCount (varProperty (num b))).put fCount (varProperty (num x))
def store (o : Object) := withF.setNode global o
def parentClass := fresh origin "Base" 0 (store initBase)
def ready := fresh ⟨9,some 8⟩ "Subclass1" 0 (parentClass.setNode global (counts 0 0))
def copy (h : Store) (b x : Nat) := h.setNode global (counts b x)

def Setup (strict : Bool) :=
  GlobalVar.FunctionBound global deny withF f 7 bindF ∧
  GlobalVar.Introduced global strict bindF baseCount (store reserveBase) ∧
  GlobalVar.Introduced global strict (store reserveBase) fCount (store declared) ∧
  GlobalVar.Placed global deny strict (store declared) baseCount (num 0) (store initBase) ∧
  TargetSuper.extendsFrom parentClass 9 8 ∧
  GlobalVar.Placed global deny strict parentClass fCount (num 0)
    (parentClass.setNode global (counts 0 0)) ∧
  TargetSuper.extendsFrom ready 11 10 ∧
  GlobalVar.Assigned global deny true ready baseCount (num 0) (num 0) ready

theorem setup (strict : Bool) : Setup strict :=
  ⟨GlobalVar.functionBound _ rfl,GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,
    GlobalVar.placed _ rfl _,TargetSuper.heritage rfl,GlobalVar.placed _ rfl _,
    TargetSuper.heritage rfl,GlobalVar.assigned _ rfl _⟩

/-- The bounded counter update requires the previous value to be zero.
Absent or repeated marks do not silently skip an increment. -/
def mark (s : TargetSuper.State) : TargetSuper.Reply V :=
  match GlobalVar.write global s.heap fCount (num 0) (num 1) with
  | none => (.error .outside,s)
  | some h => (.ok (num 3),{s with heap := h})

def body : FunctionNew.Base.Body Unit := fun _ h => do
  let t ← GlobalVar.write global h baseCount (num 0) (num 1)
  pure (.normal .undef,t)

def site : Site := ⟨11,9,TargetSuper.build (fun _ _ _ => body),mark⟩

def extra (h : Store) := (h.allocate (FunctionNew.Base.fresh 0 (.object 10))).2
def first := copy (extra ready) 1 0
def beginSecond := copy first 0 0
def markedSecond := copy first 0 1
def second := copy (extra markedSecond) 1 1
def beginThird := copy second 0 0
def third := copy (extra beginThird) 1 0
def beginFourth := copy third 0 0
def markedFourth := copy third 0 1
def fourth := copy (extra markedFourth) 1 1

def prior (h : Store) : TargetSuper.State := ⟨h,some 12⟩

def Reset (h : Store) (x : Nat) :=
  GlobalVar.Assigned global deny true h baseCount (num 1) (num 0) (copy h 0 x) ∧
  GlobalVar.Assigned global deny true (copy h 0 x) fCount (num x) (num 0) (copy h 0 0)

def Reads (h : Store) (x freshId : Nat) :=
  read h fCount (num x) ∧ read h baseCount (num 1) ∧
  TargetSuper.value (prior h) = (.ok 12,prior h) ∧
  h.node 12 = some (FunctionNew.Base.fresh 0 (.object 10)) ∧
  h.node freshId = some (FunctionNew.Base.fresh 0 (.object 10)) ∧ freshId ≠ 12

def Trial (h : Store) (before freshId after : Nat) (xs : List Argument)
    (stage : SuperCall.Stage) (t : Store) :=
  Reset h before ∧ h.node freshId = none ∧
  Invoked site xs (prior (copy h 0 0)) (.stopped stage .duplicate,prior t) ∧
  Reads t after freshId

def Observed (strict : Bool) :=
  Setup strict ∧
  Invoked site [] ⟨ready,none⟩ (.normal 12,prior first) ∧
  read first baseCount (num 1) ∧
  Trial first 0 13 1 [.mark] .bindThis second ∧
  Trial second 1 14 0 [.nested,.mark] .arguments third ∧
  Trial third 0 15 1 [.mark,.nested] .arguments fourth

theorem second_step : Trial first 0 13 1 [.mark] .bindThis second :=
  ⟨⟨GlobalVar.assigned _ rfl _,GlobalVar.assigned _ rfl _⟩,rfl,
    duplicate (vs:=[num 3]) (t:=prior markedSecond) (freshId:=13) rfl rfl rfl rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl,rfl,by decide⟩

theorem third_step : Trial second 1 14 0 [.nested,.mark] .arguments third :=
  ⟨⟨GlobalVar.assigned _ rfl _,GlobalVar.assigned _ rfl _⟩,rfl,
    nested_duplicate (freshId:=14) rfl rfl rfl _,
    get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl,rfl,by decide⟩

theorem fourth_step : Trial third 0 15 1 [.mark,.nested] .arguments fourth := by
  refine ⟨⟨GlobalVar.assigned _ rfl _,GlobalVar.assigned _ rfl _⟩,rfl,?_,
    get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl,rfl,by decide⟩
  exact .arguments (fn:=9) rfl (stopped_later (site:=site) (x:=.mark) (tail:=[.nested])
    (s:=prior beginFourth) (t:=prior markedFourth) (v:=num 3) (e:=.duplicate) (u:=prior fourth) rfl rfl)

theorem observed (strict : Bool) : Observed strict :=
  ⟨setup strict,run_iff.mp rfl,get_iff.mpr rfl,second_step,third_step,fourth_step⟩

end Order

end JsProof.Test262.DerivedThis
