import Test262GlobalLayerFlow
import Test262GlobalTopBase
import ObjectGlobalFunction
import Test262FunctionReturnFrame

/-!
Fresh global Script bindings, ordinary f1 and optional object literal. The projected global object is index 2. The optional with object is allocated at index 5 after the declaration phase.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierWalk
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (V initial)
open Compound.Env (Record)

abbrev Store := Heap Unit
def blank : Object := {}
def x := key "x"
def f := key "f1"
def obj := key "myObj"
def txt (s : Text) := Objects.Value.primitive (.text s)
def root := Record.object 2 false
def child := Record.object 5 true
def mask := Key.symbol 0

def outer := FunctionNew.ordinary (initial blank) "f1" 0
def fnSlot := blank.put f (varProperty (.object 4))
def global (g : V) := fnSlot.put x (varProperty g)
def my (g v : V) := (global g).put obj (varProperty v)
def self := Objects.Value.object 2

def prepared := outer.2.setNode 2 fnSlot
def base := outer.2.setNode 2 (global .undef)
def context (strict : Bool) (name : String) := GlobalTop.context strict name GlobalTop.absent

def lookup (strict : Bool) (name : String) (h : Store) (v : V) :=
  Compound.Env.Resolves (context strict name) h [root] (.normal (some root),h) ∧
  Compound.Env.read (context strict name) h (some root) = some (.normal (root,v),h)

def Top (strict : Bool) :=
  outer.1 = 4 ∧ outer.2.node 4 = some (FunctionNew.ordinaryFunction "f1" 0 3) ∧
  GlobalVar.FunctionBound 2 GlobalTop.absent outer.2 f 4 prepared ∧
  GlobalVar.Introduced 2 strict prepared x base

theorem top (strict : Bool) : Top strict :=
  ⟨rfl,rfl,GlobalVar.functionBound _ rfl,GlobalVar.introduced rfl _⟩

def ordinary (g : V) := outer.2.setNode 2 (global g)
def unready (g : V) := outer.2.setNode 2 (my g .undef)
def literal (v : V) := DescriptorScripts.normalObject.put x (.fresh v)
def installed (g v : V) := ((outer.2.setNode 2 (my g (.object 5))).allocate (literal v)).2

def heap (g : V) : Option V → Store
  | none => ordinary g
  | some v => installed g v

def Setup (strict : Bool) (g : V) (objectValue : Option V) :=
  let h := heap g objectValue
  Top strict ∧ lookup strict "f1" h (.object 4) ∧
  lookup strict "x" h g ∧
  match objectValue with
  | none => GlobalVar.Placed 2 GlobalTop.absent strict base x g h
  | some v =>
    let t := ((unready g).allocate (literal v)).2
    GlobalVar.Introduced 2 strict base obj (unready .undef) ∧
    GlobalVar.Placed 2 GlobalTop.absent strict (unready .undef) x g (unready g) ∧
    (unready g).node 5 = none ∧ h.node 5 = some (literal v) ∧
    GlobalVar.Placed 2 GlobalTop.absent strict t obj (.object 5) h ∧
    lookup strict "myObj" h (.object 5)

theorem setup (strict : Bool) (g : V) (objectValue : Option V) : Setup strict g objectValue := by
  cases objectValue with
  | none =>
    exact ⟨top strict,⟨Compound.Env.resolve_iff.mp rfl,rfl⟩,
      ⟨Compound.Env.resolve_iff.mp rfl,rfl⟩,GlobalVar.placed _ rfl _⟩
  | some v =>
    exact ⟨top strict,⟨Compound.Env.resolve_iff.mp rfl,rfl⟩,
      ⟨Compound.Env.resolve_iff.mp rfl,rfl⟩,GlobalVar.introduced rfl _,
      GlobalVar.placed _ rfl _,rfl,rfl,GlobalVar.placed _ rfl _,
      Compound.Env.resolve_iff.mp rfl,rfl⟩

end JsProof.Test262.IdentifierWalk
