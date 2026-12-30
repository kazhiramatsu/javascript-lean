import ObjectIntlFilterInputs
import ObjectArrayDescriptor

/-!
testIntl.js taintArray installs an inherited throwing setter on
Array.prototype at "0" and five throwing methods. The first definition
updates Array.prototype.length. The names and the forEach slot are
distinct. Dense literal and result definitions bypass the setter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResolvedRequest.Taint
open Filter (Memory State)
open Options (field)
open Assign (indexKey lengthKey)

def fn (i : Nat) := Descriptor.data (.object i) true false true
def method (o : Object) (s : String) (i : Nat) := o.put (field s) (fn i)
def base : Object :=
  let a := method (Arrays.build (some 0) 0 []) "indexOf" 12
  let b := method a "join" 13
  let c := method b "push" 14
  let d := method c "slice" 15
  let e := method d "sort" 16
  method e "forEach" 17

def setter : Descriptor := .accessor none (some 6) false true
def indexed := Arrays.withLength (base.put (indexKey 0) setter) 1 true
def a := method indexed "indexOf" 7
def b := method a "join" 8
def c := method b "push" 9
def d := method c "slice" 10
def tainted := method d "sort" 11

def objects (p : Object) : Memory :=
  ⟨[{},{},{},{},{},p,{},{},{},{},{},{},{},{},{},{},{},{},{}],{}⟩

def home (dirty : Bool) := objects (if dirty then tainted else base)
def call : Calls State := fun id _ _ h =>
  if 6 ≤ id ∧ id ≤ 11 then
    (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some 18}).2)
  else (.typeError,h)

def Slot (o : Object) (k : String) (i : Nat) (next : Object) :=
  (field k).arrayIndex = none ∧ Properties.Applied o (field k) (.full (fn i)) next

structure Installed : Prop where
  define : Arrays.Element base 0 true (indexKey 0)
    {setter:=some (some 6),enumerable:=some false,configurable:=some true} indexed
  indexOf : Slot indexed "indexOf" 7 a
  join : Slot a "join" 8 b
  push : Slot b "push" 9 c
  slice : Slot c "slice" 10 d
  sort : Slot d "sort" 11 tainted
  setter : tainted.own (indexKey 0) = some Taint.setter
  grew : tainted.own lengthKey = some (Arrays.lengthDesc 1 true)
  poison : ∀ i, 6 ≤ i → i ≤ 11 → ∀ self args h, call i self args h =
    (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some 18}).2)
  kept : ∀ dirty, Get call (home dirty) 5 (field "forEach") (.object 5) 1
    (.normal (.object 17),home dirty)
  clear : ∀ k, 3 ≤ k → k ≤ 5 → tainted.own (indexKey k) = none

theorem installed : Installed := by
  refine ⟨Arrays.element_iff.mp rfl,⟨rfl,Properties.define_iff.mp rfl⟩,
    ⟨rfl,Properties.define_iff.mp rfl⟩,⟨rfl,Properties.define_iff.mp rfl⟩,
    ⟨rfl,Properties.define_iff.mp rfl⟩,⟨rfl,Properties.define_iff.mp rfl⟩,
    rfl,rfl,?_,?_,?_⟩
  · intro i lower upper self args h
    rw [call,ite_eq_left (And.intro lower upper)]
  · intro dirty
    cases dirty <;> exact get_iff.mpr rfl
  · intro k lower upper
    match k with
    | 0 | 1 | 2 => contradiction
    | 3 | 4 | 5 => rfl
    | k+6 => exact False.elim ((Nat.not_lt_of_ge upper) (Nat.le_add_left 6 k))

end JsProof.Objects.Intl.ResolvedRequest.Taint
