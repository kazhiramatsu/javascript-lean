import Test262SmSuperPatternRead

/-!
The parent prototype carries two non-enumerable, non-configurable setter-only accessors. Save the input array before allocating the derived class. Materialize the four methods and invoke super() with the real newTarget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperPattern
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

open SmSuperAbsent (Caught caught issue after methodObject)

open SmSuperDispatch (number)
open Objects.Iteration

open SmSuperDelete (install installed Installed)

def proto0 := TargetSuper.proto (some 0) 11
def fields (i : Nat) : Properties.Fields := {setter:=some (some i)}
def proto1 := proto0.put (key "minutes") (fields 12).complete
def proto2 := proto1.put (key "intendent") (fields 13).complete
def setFn := fn 1 "set" 1

def base (p : Program) := TargetSuper.fresh TargetSuper.origin p.parent 0 SmArrayTarget.start
def init (p : Program) := stack SmArrayTarget.start
  [proto1,TargetSuper.constructor p.parent 0 1 10,setFn]
def installedBase (p : Program) := stack SmArrayTarget.start
  [proto2,TargetSuper.constructor p.parent 0 1 10,setFn,setFn]

def v (p : Program) := num p.minutes
def w (p : Program) : V := .primitive (.text p.label)
def source (p : Program) := (Arrays.literal (some 4) [some (v p),some (w p)]).getD {}
def given (p : Program) := ((installedBase p).allocate (source p)).2

def home := TargetSuper.proto (some 10) 16
def h1 := home.put (key "prepForTest") (ClassDefinition.method 17)
def h2 := h1.put (key "testAsserts") (ClassDefinition.method 18)
def h3 := h2.put (key "testProps") (ClassDefinition.method 19)
def h4 := h3.put (key "testElems") (ClassDefinition.method 20)
def f1 := fn 1 "prepForTest" 0
def f2 := fn 1 "testAsserts" 0
def f3 := fn 1 "testProps" 0
def f4 := fn 1 "testElems" 0

def layout (p : Program) (h : Object) (fs : List Object) :=
  stack (given p) (h :: TargetSuper.constructor p.child 0 11 15 :: fs)
def declared (p : Program) := layout p home []
def first (p : Program) := layout p h1 [f1]
def second (p : Program) := layout p h2 [f1,f2]
def third (p : Program) := layout p h3 [f1,f2,f3]
def ready (p : Program) := layout p h4 [f1,f2,f3,f4]
def runStart (p : Program) := enter (ready p) 15

def plan : SmSuperDispatch.Plan :=
  ⟨16,fun i => if i = 11 then some true else none,TargetSuper.build TargetSuper.noBody⟩

structure Realm (p : Program) : Prop where
  parent : Finds (base p) 11 "prototype" 10 1
  firstSetter : Properties.Applies .object ((base p).allocate setFn).2 10 (key "minutes")
    (fields 12) (.normal (.object 10),init p)
  readAgain : Finds (init p) 11 "prototype" 10 1
  secondSetter : Properties.Applies .object ((init p).allocate setFn).2 10 (key "intendent")
    (fields 13) (.normal (.object 10),installedBase p)
  data : SmSuperSpread.Allocated (installedBase p) [v p,w p] 14 (given p)
  child : SmSuperSpread.Defined 11 (given p) p.child 0 (declared p)
  prep : Installed (declared p) 15 home "prepForTest"
  prepEffect : install (declared p) 15 home "prepForTest" = first p
  check : Installed (first p) 15 h1 "testAsserts"
  checkEffect : install (first p) 15 h1 "testAsserts" = second p
  names : Installed (second p) 15 h2 "testProps"
  namesEffect : install (second p) 15 h2 "testProps" = third p
  elements : Installed (third p) 15 h3 "testElems"
  elementsEffect : install (third p) 15 h3 "testElems" = ready p
  superCall : SmSuperDispatch.Invoked plan .explicit [] 16 ⟨ready p,none⟩
    (.normal 21,⟨runStart p,some 21⟩)
  thisValue : (runStart p).node 21 = some (receiver 15)

theorem built (p : Program) : Realm p := by
  have found : SmSuperDispatch.Resolves plan ⟨ready p,none⟩ 11 true :=
    ⟨TargetSuper.constructor p.child 0 11 15,rfl,rfl,rfl⟩
  have invoke : plan.construct (ready p) 11 [] 16 = some (21,runStart p) := rfl
  exact ⟨get_iff.mpr rfl,Properties.applyOne_iff.mp rfl,get_iff.mpr rfl,Properties.applyOne_iff.mp rfl,
    SmSuperSpread.array_iff.mp rfl,⟨rfl,rfl⟩,installed rfl rfl rfl,rfl,installed rfl rfl rfl,rfl,
    installed rfl rfl rfl,rfl,installed rfl rfl rfl,rfl,
    SmSuperDispatch.forwards found invoke .explicit,rfl⟩

end JsProof.Test262.SmSuperPattern
