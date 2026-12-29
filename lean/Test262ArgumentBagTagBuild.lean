import ObjectBoundConstruct
import ObjectCallConstruct
import ObjectTag
import Test262ArgumentsRules
import Test262ArrayLengthRestoreRead

/-!
The function is a base constructor with no formals or actuals.
Its body returns its arguments object instead of the allocated this.
The getter then obtains Object.prototype.toString.call and evaluates
the tag of its own receiver. The projected realm assigns distinct
symbols to @@toStringTag and @@iterator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ArgumentBagTag
open Values Objects
open Objects.Properties (Field)
open EnumerateOwnFlag (fresh)
open ArgumentScripts (calleeKey calleeDescriptor)
open Assignments (ascii)
open CallSequence (Constructors Constructed construct_iff)

abbrev V := Objects.Value
abbrev Events := List (V × V)
abbrev Memory := Heap Events

def key (name : String) := Key.string (ascii name)
def method (i : ObjectId) := Descriptor.data (.object i) true false true
def root := ({} : Object).put (key "toString") (method 2)
def functionRoot := fresh.put (key "call") (method 4)
def function : Object := {prototype := some 3}
def ctor := function.put (key "prototype") (.data (.object 6) true false false)
def attrs := (fresh.put Field.getter.key (.fresh (.object 9))).put Field.enumerable.key
  (.fresh (.primitive (.flag true)))
def begin : Memory :=
  ⟨[root,fresh,function,functionRoot,function,ctor,fresh,function,function,function,attrs],[]⟩

def iterator := Key.symbol 1
def argument (strict : Bool) :=
  let d := calleeDescriptor strict (if strict then 8 else 5)
  ((Arguments.visible 0 []).put calleeKey d).put iterator (method 7)

def allocateThis (h : Memory) := h.allocate {prototype := some 6}
def after (strict : Bool) := ((allocateThis begin).2.allocate (argument strict)).2

def fetch (h : Memory) := some (Completion.normal (Objects.Value.object 5),h)

def constructors (strict : Bool) : Constructors Events where
  enabled := fun _ i => i == 5
  build h i vs target := do
    guard (i == 5 && target == 5 && vs.isEmpty)
    let (.normal (.object 6),t) ← get ArraySize.inert h i (key "prototype") (.object i) 2 | none
    let (self,u) := allocateThis t
    let (args,z) := u.allocate (argument strict)
    return (.normal (BoundForward.baseResult self (.object args)),z)

theorem built (strict : Bool) :
    Constructed (constructors strict) begin fetch [] (.normal 12,after strict) ∧
    Get ArraySize.inert begin 5 (key "prototype") (.object 5) 2 (.normal (.object 6),begin) ∧
    (after strict).node 11 = some {prototype := some 6} ∧
    (after strict).node 12 = some (argument strict) ∧
    (argument strict).own iterator = some (method 7) ∧
    (argument strict).own Tagging.tagKey = none ∧
    (argument strict).own calleeKey =
      some (calleeDescriptor strict (if strict then 8 else 5)) :=
  ⟨construct_iff.mp rfl,get_iff.mpr rfl,rfl,rfl,rfl,rfl,rfl⟩

def lookup (h : Memory) (i : ObjectId) (k : Key) (recv : V) :=
  get ArraySize.inert h i k recv 4

def tags : Tagging.Operations Events :=
  ⟨⟨0,fun _ => none,fun e _ _ => e⟩,⟨fun _ _ => false,fun _ _ => .ordinary⟩,
    fun _ i => {arguments := i == 12},lookup⟩

def invoke (h : Memory) (self : V) : Option (Outcome Events V) := do
  let (.normal (.object 2),t) ← lookup h 0 (key "toString") (.object 0) | none
  let (.normal (.object 4),z) ← lookup t 2 (key "call") (.object 2) | none
  Tagging.run tags z self

def TagRead (h : Memory) (self tag : V) (t : Memory) : Prop :=
  ∃ s u, Get ArraySize.inert h 0 (key "toString") (.object 0) 4 (.normal (.object 2),s) ∧
    Get ArraySize.inert s 2 (key "call") (.object 2) 4 (.normal (.object 4),u) ∧
    Tagging.Describes tags u self (.normal tag,t)

theorem invoked {h self tag t} (ok : invoke h self = some (.normal tag,t)) :
    TagRead h self tag t := by
  obtain ⟨⟨a,s⟩,first,step⟩ := Assign.bind_some_iff.mp ok
  match a with
  | .normal (.object 2) =>
    obtain ⟨⟨b,u⟩,second,step⟩ := Assign.bind_some_iff.mp step
    match b with
    | .normal (.object 4) =>
      exact ⟨s,u,get_iff.mpr first,get_iff.mpr second,Tagging.sound step⟩
    | .normal (.object 0) | .normal (.object 1) | .normal (.object 2) |
      .normal (.object 3) | .normal (.object (_+5)) | .normal (.primitive _) |
      .normal (.symbol _) | .typeError | .throwValue _ => cases step
  | .normal (.object 0) | .normal (.object 1) | .normal (.object (_+3)) |
    .normal (.primitive _) | .normal (.symbol _) | .typeError | .throwValue _ => cases step

end JsProof.Test262.ArgumentBagTag
