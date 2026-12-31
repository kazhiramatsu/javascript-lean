import Test262SmSuperUpdateLaw

/-!
The first constructor reads the replaced prototype. The second has the class prototype with a non-enumerable method. Each method discards the update result. The first object survives rebinding of d.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperUpdate
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)



open SmSuperDispatch (number)
open Values (Number)
open Objects.Update (Operation Direction Position)

open SmSuperDelete.Named (Literal literal creates)
open SmSuperDelete (Installed installed install)
def method := fn 1 "test" 0
def home := literal "test" 7
def prepared (x : String) := stack (FunctionNew.prepared x) [home,method]
def changed (x : String) := (prepared x).setNode 5
  ((FunctionNew.ordinaryFunction x 0 4).put (key "prototype") (link 6 true).2)
def instance1 (x : String) := enter (changed x) 6
def result (p : Nat) := (receiver p).put (key "1") (.fresh nan)
def complete (x : String) := ((changed x).allocate (result 6)).2
def second (p : Program) := TargetSuper.fresh TargetSuper.origin p.other 0 (complete p.base)
def proto := TargetSuper.proto (some 0) 10
def classHome := proto.put (key "test") (ClassDefinition.method 11)
def ready (p : Program) := stack (complete p.base)
  [classHome,TargetSuper.constructor p.other 0 1 9,method]
def instance2 (p : Program) := enter (ready p) 9
def done (p : Program) := ((ready p).allocate (result 9)).2

structure Trace (strict : Bool) (p : Program) : Prop where
  definition : Literal (FunctionNew.prepared p.base) (prepared p.base) 6 "test" 0
  mutation : Set deny (prepared p.base) 5 (key "prototype") (.object 6) (.object 5) 1
    (.normal true,changed p.base)
  constructed : FunctionNew.Base.Constructed deny FunctionNew.noop 0 5 1 (changed p.base)
    (.normal (.object 8),instance1 p.base)
  get : Finds (instance1 p.base) 8 "test" 7 2
  pre : Updated (instance1 p.base) 6 8 (complete p.base)
  decrement : Update.Executes (act strict 6 8) ⟨.dec,.before⟩ (instance1 p.base) (.normal nan,complete p.base)
  method : Installed (second p) 9 proto "test"
  installed : install (second p) 9 proto "test" = ready p
  defaultConstructor : FunctionNew.Base.Constructed deny FunctionNew.noop 0 10 1 (ready p)
    (.normal (.object 12),instance2 p)
  lookup : Finds (instance2 p) 12 "test" 11 2
  post : Updated (instance2 p) 9 12 (done p)
  increment : Update.Executes (act true 9 12) ⟨.inc,.after⟩ (instance2 p) (.normal nan,done p)
  bothRetained : Get deny (done p) 8 (key "1") (.object 8) 1 (.normal nan,done p)
  firstIntact : (done p).node 6 = some home
  secondIntact : (done p).node 9 = some classHome

theorem trace (strict : Bool) (p : Program) : Trace strict p := by
  have one : Updated (instance1 p.base) 6 8 (complete p.base) :=
    updated (o:=home) (r:=receiver 6) rfl rfl rfl rfl rfl rfl
  have two : Updated (instance2 p) 9 12 (done p) :=
    updated (o:=classHome) (r:=receiver 9) rfl rfl rfl rfl rfl rfl
  exact ⟨creates _ _ _,set_iff.mpr rfl,FunctionNew.Base.construct_iff.mp rfl,
    get_iff.mpr rfl,one,one.executed _ _,installed rfl rfl rfl,rfl,
    FunctionNew.Base.construct_iff.mp rfl,get_iff.mpr rfl,two,two.executed _ _,
    get_iff.mpr rfl,rfl,rfl⟩

end JsProof.Test262.SmSuperUpdate
