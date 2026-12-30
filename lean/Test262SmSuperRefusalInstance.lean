import Test262SmSuperRefusalLaw

/-!
Each accessor expression creates a fresh ordinary function. Object.defineProperty receives only the attributes present in that source literal. The constructor's implicit undefined return selects the newly allocated instance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRefusal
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

namespace Own
open SmSuperDelete (install Installed installed)
open FunctionNew (ordinary ordinaryPrototype ordinaryFunction)
def home := TargetSuper.proto (some 0) 12
def p1 := home.put (key "f1") (ClassDefinition.method 13)
def p2 := p1.put (key "f2") (ClassDefinition.method 14)
def p3 := p2.put (key "f3") (ClassDefinition.method 15)
def p4 := p3.put (key "f4") (ClassDefinition.method 16)
def cls (x : String) (p : Object) (fs : List Object) :=
  stack SmSuperAbsent.start (p :: TargetSuper.constructor x 0 1 11 :: fs)
def start (x : String) := cls x home []
def first (x : String) := cls x p1 [fn 1 "f1" 0]
def second (x : String) := cls x p2 [fn 1 "f1" 0,fn 1 "f2" 0]
def third (x : String) := cls x p3 [fn 1 "f1" 0,fn 1 "f2" 0,fn 1 "f3" 0]
def ready (x : String) := cls x p4 [fn 1 "f1" 0,fn 1 "f2" 0,fn 1 "f3" 0,fn 1 "f4" 0]

structure Class (x : String) : Prop where
  created : TargetSuper.fresh TargetSuper.origin x 0 SmSuperAbsent.start = start x
  one : Installed (start x) 11 home "f1"
  after1 : install (start x) 11 home "f1" = first x
  two : Installed (first x) 11 p1 "f2"
  after2 : install (first x) 11 p1 "f2" = second x
  three : Installed (second x) 11 p2 "f3"
  after3 : install (second x) 11 p2 "f3" = third x
  four : Installed (third x) 11 p3 "f4"
  after4 : install (third x) 11 p3 "f4" = ready x

theorem prepared (x : String) : Class x :=
  ⟨rfl,installed rfl rfl rfl,rfl,installed rfl rfl rfl,rfl,installed rfl rfl rfl,rfl,
    installed rfl rfl rfl,rfl⟩

def data (v : Nat) : Properties.Fields :=
  {writable:=some false,configurable:=some true,value:=some (num v)}
def getOnly : Properties.Fields := {configurable:=some true,getter:=some (some 19)}
def setOnly : Properties.Fields := {configurable:=some true,setter:=some (some 21)}
def pair : Properties.Fields :=
  {configurable:=some true,getter:=some (some 23),setter:=some (some 25)}
def x1 (v : Nat) := (receiver 11).put (key "prop1") (data v).complete
def x2 (v : Nat) := (x1 v).put (key "prop2") getOnly.complete
def x3 (v : Nat) := (x2 v).put (key "prop3") setOnly.complete
def x4 (v : Nat) := (x3 v).put (key "prop4") pair.complete

def after1 (x : String) (n : Nat) := stack (ready x) [x1 n]
def f1 := [ordinaryPrototype 19,ordinaryFunction "get" 0 18]
def f2 := [ordinaryPrototype 21,ordinaryFunction "set" 1 20]
def f3 := [ordinaryPrototype 23,ordinaryFunction "get" 0 22]
def f4 := [ordinaryPrototype 25,ordinaryFunction "set" 1 24]
def after2 (x : String) (n : Nat) := stack (ready x) (x2 n :: f1)
def after3 (x : String) (n : Nat) := stack (ready x) (x3 n :: (f1 ++ f2))
def instanceHeap (x : String) (n : Nat) :=
  stack (ready x) (x4 n :: (f1 ++ f2 ++ f3 ++ f4))

def Applied (h : Store) (field : String) (fields : Properties.Fields) (t : Store) :=
  Properties.Applies .object h 17 (key field) fields (.normal (.object 17),t)

def put (h : Store) (i : Nat) (name : String) (fields : Properties.Fields) : Option Store := do
  let (.normal (.object j),t) ← Properties.applyOne .object h i (key name) fields | none
  guard (j = i)
  pure t
def body (v : Nat) : FunctionNew.Base.Body Unit := fun i h => do
  let a ← put h i "prop1" (data v)
  let b ← put (ordinary a "get" 0).2 i "prop2" getOnly
  let c ← put (ordinary b "set" 1).2 i "prop3" setOnly
  let d ← put (ordinary (ordinary c "get" 0).2 "set" 1).2 i "prop4" pair
  pure (.normal .undef,d)

structure Created (x : String) (n : Nat) : Prop where
  defined : Class x
  one : Applied (enter (ready x) 11) "prop1" (data n) (after1 x n)
  two : Applied (ordinary (after1 x n) "get" 0).2 "prop2" getOnly (after2 x n)
  three : Applied (ordinary (after2 x n) "set" 1).2 "prop3" setOnly (after3 x n)
  four : Applied (ordinary (ordinary (after3 x n) "get" 0).2 "set" 1).2 "prop4" pair (instanceHeap x n)
  constructor : FunctionNew.Base.Constructed deny (body n) 0 12 1 (ready x)
    (.normal (.object 17),instanceHeap x n)
  own : (instanceHeap x n).node 17 = some (x4 n)

theorem applied {h t field f} (ok : Applied h field f t) : put h 17 field f = some t :=
  repack (Properties.applyOne_iff.mpr ok) rfl

theorem create (x : String) (n : Nat) : Created x n := by
  have a : Applied (enter (ready x) 11) "prop1" (data n) (after1 x n) := Properties.applyOne_iff.mp rfl
  have b : Applied (ordinary (after1 x n) "get" 0).2 "prop2" getOnly (after2 x n) :=
    Properties.applyOne_iff.mp rfl
  have c : Applied (ordinary (after2 x n) "set" 1).2 "prop3" setOnly (after3 x n) :=
    Properties.applyOne_iff.mp rfl
  have d : Applied (ordinary (ordinary (after3 x n) "get" 0).2 "set" 1).2
      "prop4" pair (instanceHeap x n) := Properties.applyOne_iff.mp rfl
  have done : body n 17 (enter (ready x) 11) = some (.normal .undef,instanceHeap x n) :=
    repack (applied a) (repack (applied b) (repack (applied c) (repack (applied d) rfl)))
  exact ⟨prepared _,a,b,c,d,.entered (out:=(.normal .undef,instanceHeap x n)) (i:=17)
    (value:=.object 11) (t:=ready x) (u:=enter (ready x) 11) (get_iff.mpr rfl) rfl done,rfl⟩

end Own

end JsProof.Test262.SmSuperRefusal
