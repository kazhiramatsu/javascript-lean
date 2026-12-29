import Test262TypedChange
import Test262TypedCallbackLengthDescriptor

/-!
Length redefinitions use configurable accessor descriptors. The setter
is absent throughout. A projected read through the prototype chain
records the exact new getter, receiver, argument list and captured value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

open TypedChange (Row Action Origin Invoked)
open TypedCallbackLength (Installation ownBase installed parent)
open TypedArrayFamily (address)
open Assign (lengthKey)
open Properties (Fields Applied)
abbrev Trace := List (ObjectId × V × List V)

def token (n : Nat) := 40+n

def shared (n : Nat) : Object :=
  {properties:=[(lengthKey,.accessor (some (token n)) none false true)]}

theorem initially : parent = shared 0 := rfl

def fields (n : Nat) : Fields := {getter:=some (some (token n))}

def state (n : Nat) : Heap Trace :=
  ⟨[{prototype:=some 1},{prototype:=some 2},shared n],[]⟩

def accessor (k : Nat) : Calls Trace := fun id receiver args h =>
  (.normal (num k),{h with extra:=h.extra ++ [(id,receiver,args)]})

def Captured (n k : Nat) :=
  Get (accessor k) (state n) 0 lengthKey (.object 0) 3
    (.normal (num k),{state n with extra:=[(token n,.object 0,[])]})

theorem capture (n k : Nat) : Captured n k := Objects.get_iff.mpr rfl

inductive Reads (n k : Nat) : Nat → Trace → Trace → Prop where
  | done : Reads n k 0 t t
  | next : Get (accessor k) {state n with extra:=t} 0 lengthKey (.object 0) 3
      (.normal (num k),{state n with extra:=u}) →
      u = t ++ [(token n,.object 0,[])] →
      Reads n k i u v → Reads n k (i+1) t v

theorem repeatedly (n k count : Nat) (t : Trace) : ∃ v, Reads n k count t v := by
  induction count generalizing t with
  | zero => exact ⟨_,.done⟩
  | succ i ih =>
    obtain ⟨v,rest⟩ := ih (t ++ [(token n,.object 0,[])])
    exact ⟨v,.next (Objects.get_iff.mpr rfl) rfl rest⟩

def Preserves (op : Action) (o t : Object) :=
  t.prototype = o.prototype ∧ t.own (key op.name) = o.own (key op.name) ∧
    t.own (key "constructor") = o.own (key "constructor")

theorem preserve (op : Action) {o t : Object} {d : Fields} (ok : Applied o lengthKey d t) :
    Preserves op o t :=
  ⟨ok.frame.1,ok.frame.2.2 _ (by cases op <;> simp only [Action.name] <;> decide),ok.frame.2.2 _ (by decide)⟩

structure Redefined (op : Action) (n k : Nat) : Prop where
  fresh : token n < token (n+1)
  permitted : Applied (shared n) lengthKey (fields (n+1)) (shared (n+1))
  frame : Preserves op (shared n) (shared (n+1))
  probe : Captured (n+1) k

theorem redefine (op : Action) (n k : Nat) : Redefined op n k := by
  have step : Applied (shared n) lengthKey (fields (n+1)) (shared (n+1)) :=
    ⟨.accessor (some (token (n+1))) none false true,by
      change Properties.Allowed true (some (.accessor (some (token n)) none false true)) _ _
      exact ⟨rfl,.inl rfl,rfl⟩,by
      rw [Properties.install,ite_eq_right]
      · rfl
      · intro bad
        have old : (shared n).own lengthKey = some (.accessor (some (token n)) none false true) := rfl
        rw [old] at bad
        have eq : token n = token (n+1) := Option.some.inj
          (Descriptor.accessor.inj (Option.some.inj bad)).1
        exact Nat.ne_of_lt (Nat.lt_succ_self _) eq⟩
  exact ⟨Nat.lt_succ_self _,step,preserve op step,capture _ _⟩

structure Own (op : Action) (e : Element) (k : Nat) : Prop where
  defined : Installation e (.data k) false
  frame : Preserves op (ownBase e) (installed e (.data k) false)

theorem own (op : Action) (e : Element) (k : Nat) : Own op e k :=
  let hit := TypedCallbackLength.installation e (.data k) false
  ⟨hit,preserve op hit.applied⟩
end JsProof.Test262.TypedChangeLength
