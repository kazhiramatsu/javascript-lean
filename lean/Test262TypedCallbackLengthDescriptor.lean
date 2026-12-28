import Test262TypedCallback
import ObjectDefineOwn

/-!
A length property can be replaced on the common prototype or
installed on a concrete prototype or instance. Preserve the actual
attribute defaults in both cases. A control Get through the instance
projection distinguishes an unused getter from an uninstalled one.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method ret close binding increment)
open TypedArrayFamily (address shared parentNode holderNode)
open Assign (lengthKey)

open Properties (Fields Applied)

inductive Shadow where
  | counted
  | poisoned
  | data (n : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

def Shadow.getter (site : Nat) : Shadow → ObjectId
  | .counted => secondId+10
  | _ => secondId+11+site

def Shadow.fields (site : Nat) (d : Shadow) (configurable : Bool := false) : Fields :=
  let cfg := if configurable then some true else none
  match d with
  | .data n => {value:=some (num n),configurable:=cfg}
  | _ => {getter:=some (some (d.getter site)),configurable:=cfg}

def Shadow.get (d : Shadow) : Calls Nat := fun _ _ _ h =>
  match d with
  | .counted => (.normal (num 0),{h with extra:=h.extra+1})
  | .poisoned => (.throwValue (.object TypedCallback.errorId),h)
  | .data _ => (.typeError,h)

def ownBase (k : Element) : Object := {prototype:=some (address .prototype k)}
def concrete (k : Element) := holderNode k .prototype (.named "length")
def parent := parentNode .prototype (.named "length")
def installed (k : Element) (d : Shadow) (cfg : Bool) :=
  (ownBase k).put lengthKey (d.fields 0 cfg).complete

def hypothetical (k : Element) (d : Shadow) (cfg : Bool) : Heap Nat :=
  ⟨[installed k d cfg],0⟩

def observed (h : Heap Nat) : Shadow → Outcome Nat V
  | .counted => (.normal (num 0),{h with extra:=h.extra+1})
  | .poisoned => (.throwValue (.object TypedCallback.errorId),h)
  | .data n => (.normal (num n),h)

theorem valid (site : Nat) (d : Shadow) (cfg : Bool) : (d.fields site cfg).valid = true := by
  cases d <;> rfl

theorem ordinary : TypedArrayIndex.Classified lengthKey .ordinary :=
  TypedArrayIndex.classified_iff.mp rfl

theorem defined (k : Element) (d : Shadow) (cfg : Bool) :
    Applied (ownBase k) lengthKey (d.fields 0 cfg) (installed k d cfg) :=
  Properties.define_iff.mp ((Properties.create_iff rfl).mpr ⟨valid _ _ _,rfl,rfl⟩)

theorem read_control (k : Element) (d : Shadow) (cfg : Bool) :
    let h := hypothetical k d cfg
    Get d.get h 0 lengthKey (.object 0) 1 (observed h d) := by
  cases d <;> cases cfg <;> exact get_iff.mpr rfl

theorem chain (k : Element) (d : Shadow) :
    Applied (concrete k) lengthKey (d.fields 1) ((concrete k).put lengthKey (d.fields 1).complete) ∧
    ∃ updated, Applied parent lengthKey (d.fields 2) updated := by
  refine ⟨Properties.define_iff.mp ((Properties.create_iff rfl).mpr ⟨valid _ _ _,rfl,rfl⟩),?_⟩
  have original : parent.own lengthKey = some (.accessor (some 40) none false true) := rfl
  refine ⟨_,(d.fields 2).merge (.accessor (some 40) none false true),?_,rfl⟩
  rw [original]
  exact ⟨valid _ _ _,.inl rfl,rfl⟩

theorem different (m : Method) :
    (key (TypedCallback.name m)) ≠ lengthKey := by cases m <;> decide

theorem preserves (m : Method) (step : Applied o lengthKey fields next) :
    next.prototype = o.prototype ∧ next.own (key (TypedCallback.name m)) =
      o.own (key (TypedCallback.name m)) ∧ next.own (key "constructor") = o.own (key "constructor") :=
  ⟨step.frame.1,step.frame.2.2 _ (different m),step.frame.2.2 _ (by decide)⟩

structure Installation (k : Element) (d : Shadow) (cfg : Bool) : Prop where
  routed : TypedArrayIndex.Classified lengthKey .ordinary
  applied : Applied (ownBase k) lengthKey (d.fields 0 cfg) (installed k d cfg)
  control : let h := hypothetical k d cfg
            Get d.get h 0 lengthKey (.object 0) 1 (observed h d)
  unchanged : ∀ m, (installed k d cfg).own (key (TypedCallback.name m)) =
    (ownBase k).own (key (TypedCallback.name m))

theorem installation (k : Element) (d : Shadow) (cfg : Bool) : Installation k d cfg :=
  ⟨ordinary,defined k d cfg,read_control k d cfg,
    fun m => (preserves m (defined k d cfg)).2.1⟩
end JsProof.Test262.TypedCallbackLength
