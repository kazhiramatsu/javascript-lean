import Test262SmSuperDepthBase

/-!
Both short programs reach the middle method on the same receiver as the outer call. Each writes in order, then reads both flags from the receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDepth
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
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
def saveFlag (h : Store) (i : Nat) (name : String) : Option (Outcome Unit V) := do
  let (.normal true,t) ← Objects.set deny h i (key name) (flag true) (.object i) 5 | none
  pure (.normal .undef,t)

def runBase (h : Store) (f actual : V) :=
  match f,actual with
  | .object 8,.object i => saveFlag h i "baseCalled"
  | _,_ => none

def inheritCall (home i : Nat) := SuperRef.call hooks home
  (constant (.object i)) (constant (str "testChain"))

def runMiddle (h : Store) (f actual : V) :=
  match f,actual with
  | .object 11,.object i => Objects.Compound.chain (saveFlag h i "middleCalled")
      fun _ u => inheritCall 9 i runBase u
  | _,_ => none

def Middle (h : Store) (i p : Nat) :=
  Objects.Set deny h i (key "middleCalled") (flag true) (.object i) 5
    (.normal true,bornStage h i p)
def Base (h : Store) (i p : Nat) :=
  Objects.Set deny (bornStage h i p) i (key "baseCalled") (flag true) (.object i) 5
    (.normal true,secondStage h i p)
def Seen (h : Store) (i : Nat) (s : String) :=
  Get deny h i (key s) (.object i) 1 (.normal (flag true),h)

structure Calls (h : Store) (i p f : Nat) : Prop where
  outer : Finds h i "testChain" f 2
  route : SmSuperHome.Dispatch h p 9 "testChain" 11 (.object i)
  middle : Middle h i p
  inner : SmSuperHome.Dispatch (bornStage h i p) 9 6 "testChain" 8 (.object i)
  base : Base h i p
  combined : inheritCall p i runMiddle h = some (.normal .undef,secondStage h i p)
  middleFlag : Seen (secondStage h i p) i "middleCalled"
  baseFlag : Seen (secondStage h i p) i "baseCalled"

theorem calls {h i p f}
    (outer : Finds h i "testChain" f 2)
    (route : SmSuperHome.Dispatch h p 9 "testChain" 11 (.object i))
    (m : Middle h i p)
    (inner : SmSuperHome.Dispatch (bornStage h i p) 9 6 "testChain" 8 (.object i))
    (b : Base h i p)
    (one : Seen (secondStage h i p) i "middleCalled")
    (two : Seen (secondStage h i p) i "baseCalled") : Calls h i p f := by
  refine ⟨outer,route,m,inner,b,?_,one,two⟩
  unfold inheritCall
  rw [route.call]
  have first : saveFlag h i "middleCalled" = some (.normal .undef,bornStage h i p) := by
    unfold saveFlag
    rw [set_iff.mp m];rfl
  change Objects.Compound.chain (saveFlag h i "middleCalled") _ = _
  rw [first]
  change inheritCall 9 i runBase (bornStage h i p) = _
  unfold inheritCall
  rw [inner.call]
  change saveFlag _ i "baseCalled" = _
  unfold saveFlag
  rw [set_iff.mp b];rfl

theorem first_calls : Calls born 15 12 14 :=
  calls (get_iff.mpr rfl) (dispatch (o:=home 9 13 14) (a:=home 6 10 11) rfl rfl rfl rfl _)
    (set_iff.mpr rfl) (dispatch (o:=home 6 10 11) (a:=home 0 7 8) rfl rfl rfl rfl _)
    (set_iff.mpr rfl) (get_iff.mpr rfl) (get_iff.mpr rfl)

theorem second_calls : Calls second 19 16 18 :=
  calls (get_iff.mpr rfl) (dispatch (o:=home 9 17 18) (a:=home 6 10 11) rfl rfl rfl rfl _)
    (set_iff.mpr rfl) (dispatch (o:=home 6 10 11) (a:=home 0 7 8) rfl rfl rfl rfl _)
    (set_iff.mpr rfl) (get_iff.mpr rfl) (get_iff.mpr rfl)

end JsProof.Test262.SmSuperDepth
