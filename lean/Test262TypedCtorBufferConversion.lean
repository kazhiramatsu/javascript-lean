import Test262TypedCtorBufferSyntax
import ObjectExoticPrimitive

/-!
ECMA-262 §§7.1.1 and 7.1.22. Object arguments first consult
@@toPrimitive, then call valueOf on the original holder. A throwing
callback allocates a Test262Error instance. A detaching callback returns
its numeric operand after updating the same buffer observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

open DataViews (toIndex)
open TypedArrays (Capacity)

structure State where
  cap : Capacity
  detached : Nat := 0

def State.drop (s : State) : State := ⟨.detached,s.detached+1⟩

def Backing.bytes (b : Backing) (e : Element) : Nat :=
  match b.size with
  | .bytes n => n
  | .units n => n * e.bytes

def start (e : Element) (b : Backing) (gone : Bool) :=
  let s : State := ⟨.live (b.bytes e),0⟩
  if gone then s.drop else s

def index (n : Nat) :=
  if n ≤ ArraySearch.limit then Except.ok n else toIndex (.ofNat n)

theorem index_same (n : Nat) : index n = toIndex (.ofNat n) := by
  rw [index]
  split
  next small => exact (DataViews.index_natural small).symm
  next => rfl

namespace Coercion

abbrev World := Heap State
def methodNode := ({prototype := some 0} : Object).put Conversion.valueOfKey
  (.data (.object 2) true true true)
def proto := ({prototype := some 0} : Object).put (key "constructor") (.data (.object 3) true false true)
def realm (s : State) : World := ⟨[{},methodNode,{},{},proto],s⟩
def exception := Objects.Value.object 5

def call (n : Option Nat) : Calls State := fun method receiver args h =>
  match method,receiver,args with
  | 2,.object 1,[] =>
    match n with
    | none =>
      let (i,h) := h.allocate {prototype := some 4}
      (.throwValue (.object i),h)
    | some m => (.normal (TypedArrayBrands.number m),{h with extra := h.extra.drop})
  | _,_,_ => (.typeError,h)

def ops (n : Option Nat) : Conversion.Operations State :=
  ⟨fun h i k => Objects.get (call n) h i k (.object i) 2,
   fun _ v => decide (v = .object 2),
   fun h method receiver args =>
     match method with
     | .object i => some (call n i receiver args h)
     | _ => none⟩

def From (s : State) (n : Option Nat) :=
  Conversion.Exotic.FromObject (ops n) 0 (realm s) 1 (some .number)

theorem called (s : State) (n : Nat) :
    From s (some n) (.normal (TypedArrayBrands.number n),realm s.drop) :=
  Conversion.Exotic.fromObject_iff.mp rfl

def Raised (s : State) :=
  let h := ((realm s).allocate {prototype := some 4}).2
  From s none (.throwValue exception,h) ∧
    (realm s).node 5 = none ∧ h.node 5 = some {prototype := some 4} ∧
    Get (call none) h 5 (key "constructor") exception 2 (.normal (.object 3),h)

theorem thrown (s : State) : Raised s :=
  ⟨Conversion.Exotic.fromObject_iff.mp rfl,rfl,Heap.node_allocate _ _,get_iff.mpr rfl⟩

end Coercion

def widthOf (e : Element) (width : Bool) := if width then e.bytes else 1

def Argument.coerce (e : Element) (a : Argument) (s : State) : Except Error Nat × State :=
  match a with
  | .missing | .undef => (.ok 0,s)
  | .number x => (toIndex x,s)
  | .units n => (index (n * e.bytes),s)
  | .symbol => (.error .typeError,s)
  | .throwing => (.error (.thrown Coercion.exception),s)
  | .detach wide => (index (widthOf e wide),s.drop)

inductive Coerced (e : Element) (s : State) : Argument → Except Error Nat × State → Prop where
  | omitted : Coerced e s .missing (.ok 0,s)
  | undefined : Coerced e s .undef (.ok 0,s)
  | number : Coerced e s (.number x) (toIndex x,s)
  | units : Coerced e s (.units n) (toIndex (.ofNat (n * e.bytes)),s)
  | symbol : Coerced e s .symbol (.error .typeError,s)
  | thrown : Coercion.Raised s →
      Coerced e s .throwing (.error (.thrown Coercion.exception),s)
  | detached : Coercion.From s (some (widthOf e wide))
      (.normal (TypedArrayBrands.number (widthOf e wide)),Coercion.realm s.drop) →
      Coerced e s (.detach wide) (toIndex (.ofNat (widthOf e wide)),s.drop)

theorem coerce_iff {e a s out} : Argument.coerce e a s = out ↔ Coerced e s a out := by
  constructor
  · rintro rfl
    cases a with
    | missing => exact .omitted
    | undef => exact .undefined
    | number => exact .number
    | units => rw [Argument.coerce,index_same];exact .units
    | symbol => exact .symbol
    | throwing => exact .thrown (Coercion.thrown _)
    | detach => rw [Argument.coerce,index_same];exact .detached (Coercion.called _ _)
  · intro steps
    cases steps with
    | units | detached => rw [Argument.coerce,index_same]
    | _ => rfl

def Argument.count (e : Element) (a : Argument) : Option (DataViews.Conversion State Nat) :=
  match a with
  | .missing | .undef => none
  | _ => some (a.coerce e)

def Call.input (c : Call) (e : Element) (b : Backing) : TypedArrays.Region.Input State :=
  ⟨e,bufferId,!b.resizable,c.offset.coerce e,c.count.count e,State.cap⟩

def Call.Converted (c : Call) (e : Element) (b : Backing) : Prop :=
  ∀ s, Coerced e s c.offset ((c.input e b).offset s) ∧
    ∀ k, (c.input e b).count = some k → Coerced e s c.count (k s)

theorem Call.converted (c : Call) (e : Element) (b : Backing) : c.Converted e b := by
  intro s
  refine ⟨coerce_iff.mp rfl,?_⟩
  intro k present
  change c.count.count e = some k at present
  cases resolved : c.count <;> rw [resolved] at present <;> cases present <;>
    exact coerce_iff.mp rfl
end JsProof.Test262.TypedCtorBuffer
