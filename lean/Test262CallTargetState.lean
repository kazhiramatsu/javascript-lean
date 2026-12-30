import Test262CallTargetFrame

/-!
The ordinary functions and their own prototype objects are allocated in the projected realm. The custom constructor is initialized before the observation variable. The getter instead uses a fresh non-constructible function and an accessor descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallTarget
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)

def root : Object := {prototype := some 0}
def arr : Object := Arrays.build (some 0) 0 []
def empty : Object := Arrays.build (some 5) 0 []
def initial := ((FunctionNew.start.allocate root).2.allocate arr).2
def f := key "f"
def custom := key "customNewTarget"
def obj := key "obj"
def put (h : Store) (o : Object) := h.setNode global o

def declared := (ordinary initial "f" 0).2
def first := root.put f (varProperty (.object 7))
def bound := put declared first
def normal (v : V) := first.put slot (varProperty v)
def ready (v : V) := put declared (normal v)
def read (h : Store) (k : Key) (v : V) :=
  Get deny h global k (.object global) 1 (.normal v,h)

def Declared (strict : Bool) :=
  initial.node 7 = none ∧ declared.node 7 = some (FunctionNew.ordinaryFunction "f" 0 6) ∧
  GlobalVar.FunctionBound global deny declared f 7 bound ∧
  GlobalVar.Introduced global strict bound slot (ready .undef) ∧
  GlobalVar.Placed global deny strict (ready .undef) slot null (ready null) ∧
  read (ready null) f (.object 7) ∧ read (ready null) slot null

theorem basic (strict : Bool) : Declared strict :=
  ⟨rfl,rfl,GlobalVar.functionBound _ rfl,GlobalVar.introduced rfl _,
   GlobalVar.placed _ rfl _,get_iff.mpr rfl,get_iff.mpr rfl⟩

def before := first.put custom (varProperty .undef)
def pending := put declared before
def reserved := put declared (before.put slot (varProperty .undef))
def made := (ordinary reserved "customNewTarget" 0).2
def extra (v : V) :=
  ((first.put custom (varProperty (.object 9))).put slot (varProperty v))
def supplied (v : V) := put made (extra v)

def Custom (strict : Bool) :=
  GlobalVar.FunctionBound global deny declared f 7 bound ∧
  GlobalVar.Introduced global strict bound custom pending ∧
  GlobalVar.Introduced global strict pending slot reserved ∧
  reserved.node 9 = none ∧ made.node 9 =
    some (FunctionNew.ordinaryFunction "customNewTarget" 0 8) ∧
  GlobalVar.Placed global deny strict made custom (.object 9) (supplied .undef) ∧
  GlobalVar.Placed global deny strict (supplied .undef) slot null (supplied null) ∧
  read (supplied null) f (.object 7) ∧ read (supplied null) custom (.object 9)

theorem customized (strict : Bool) : Custom strict :=
  ⟨GlobalVar.functionBound _ rfl,GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,
    rfl,rfl,GlobalVar.placed _ rfl _,GlobalVar.placed _ rfl _,get_iff.mpr rfl,get_iff.mpr rfl⟩

def m := key "m"
def handle := GeneratorMeta.fn 1 "get m" 0
def getter := root.put m (.accessor (some 7) none true true)
def newSlot (v : V) := root.put slot (varProperty v)
def withSlot := put initial (newSlot .undef)
def objectSlot (v : V) := (newSlot v).put obj (varProperty .undef)
def withObject (v : V) := put initial (objectSlot v)
def created := (((withObject null).allocate root).2.allocate handle).2
def populated := created.setNode 6 getter
def memberState (v : V) := put populated ((newSlot v).put obj (varProperty (.object 6)))

def Literal (strict : Bool) :=
  GlobalVar.Introduced global strict initial slot withSlot ∧
  GlobalVar.Introduced global strict withSlot obj (withObject .undef) ∧
  GlobalVar.Placed global deny strict (withObject .undef) slot null (withObject null) ∧
  created.node 6 = some root ∧ created.node 7 = some handle ∧
  Properties.Applied root m {getter := some (some 7),enumerable := some true, configurable := some true} getter ∧
  GlobalVar.Placed global deny strict populated obj (.object 6) (memberState null) ∧
  read (memberState null) obj (.object 6)

theorem literal (strict : Bool) : Literal strict :=
  ⟨GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,GlobalVar.placed _ rfl _,
   rfl,rfl,Properties.define_iff.mp rfl,GlobalVar.placed _ rfl _,get_iff.mpr rfl⟩

end JsProof.Test262.CallTarget
