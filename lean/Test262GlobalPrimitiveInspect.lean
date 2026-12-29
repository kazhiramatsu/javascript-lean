import Test262GlobalPrimitiveVars
import ObjectDescriptor

/-!
Construct a fresh data descriptor object in FromPropertyDescriptor order, assign it to desc and read back all tested fields. A separate projection for the for-in test uses the same effectful iterator as the global visibility client, even when prop itself is enumerated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalPrimitive
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)

open JsProof.Objects.ForIn (stop from_node From)
open GlobalVisibility (Binding Loop)

def snapshot (proto : Option ObjectId) (v : V) (w e c : Bool) : Object :=
  let o : Object := {prototype := proto}
  let o := o.put (varKey "value") (.fresh v)
  let o := o.put (varKey "writable") (.fresh (.primitive (.flag w)))
  let o := o.put (varKey "enumerable") (.fresh (.primitive (.flag e)))
  o.put (varKey "configurable") (.fresh (.primitive (.flag c)))

inductive Field where
  | writable | enumerable | configurable
  deriving DecidableEq, Lean.ToExpr

def Field.label : Field → String
  | .writable => "writable"
  | .enumerable => "enumerable"
  | .configurable => "configurable"

def Field.bit (d : Descriptor) (f : Field) : Bool :=
  let full := Objects.Properties.Fields.full d
  match f with
  | .writable => full.writable.getD false
  | .enumerable => full.enumerable.getD false
  | .configurable => full.configurable.getD false

theorem snapshot_own (v : V) (w e c : Bool) (proto : Option ObjectId) (f : Field) :
    (snapshot proto v w e c).own (varKey f.label) =
      some (.fresh (.primitive (.flag (Field.bit (.data v w e c) f)))) := by
  cases f <;> rfl

def packet (proto : Option ObjectId) (x : Name) :=
  snapshot proto (.primitive x.value) false false false

def shown (proto : Option ObjectId) (x : Name) :=
  let pair := (declare x .desc).allocate (packet proto x)
  setVar x .desc (.object pair.1) pair.2

theorem descriptor (x : Name) (proto : Option ObjectId) :
    let h := declare x .desc
    let pair := h.allocate (packet proto x)
    let t := shown proto x
    Fixed x h 0 ∧ h.node pair.1 = none ∧ Committed x .desc (.object pair.1) pair.2 t ∧
      ∀ (call : Calls (Option Text)) (f : Field),
        Get call t pair.1 (varKey f.label) (.object pair.1) 1
          (.normal (.primitive (.flag (Field.bit x.fixed f))),t) := by
  have fresh := Heap.allocate_fresh (declare x .desc) (packet proto x)
  refine ⟨declared_fixed _ _ _,fresh,stored rfl _,?_⟩
  intro call f
  exact ⟨_,.own (o:=packet proto x) rfl (snapshot_own _ _ _ _ _ f),.data⟩

def loopVar := Binding.property (ascii Variable.prop.word) false

def Iterated (x : Name) (ks : List Text) (t : Store) :=
  Loop loopVar 0 [ascii x.word] (declare x .prop) ks t ∧
    ascii Variable.prop.word ∈ ks ∧ ascii x.word ∉ ks ∧
    ∀ name, ks.getLast? = some name →
      ∀ call, Get call t 0 Variable.prop.key (.object 0) 1
        (.normal (.primitive (.text name)),t)

theorem enumerated (x : Name) : ∃ ks t, Iterated x ks t := by
  have endOfChain : From (declare x .prop) none 1 := fun _ _ le => stop rfl le
  have node : (declare x .prop).node 0 = some (holder x .prop false) := rfl
  have done_ := from_node node endOfChain [] _ (Nat.le_refl _)
  have bound : loopVar.Bound 0 (declare x .prop) :=
    ⟨_,_,node,Object.own_put _ _ _⟩
  have absent := (declared_fixed x .prop false).hidden
  have safe : GlobalVisibility.Hidden (declare x .prop) 0 [ascii x.word] := by
    intro k mem
    cases mem with
    | head => exact absent
    | tail _ m => cases m
  obtain ⟨ks,t,run⟩ := GlobalVisibility.completed done_ bound safe
  refine ⟨ks,t,run,run.iterated bound,fun m => absent ((run.2.2.2.2.2 _).mp m),?_⟩
  intro k last call
  obtain ⟨_,updated,_⟩ := run.latest last
  exact (updated call).2

def infGlobal := (locked .infinity).put (varKey "Number") (.data (.object 1) true false true)
def number : Object := ({} : Object).put (varKey "POSITIVE_INFINITY") Name.infinity.fixed
def numeric : Store := ⟨[infGlobal,number],none⟩

theorem positive_infinity (call : Calls (Option Text)) :
    Fixed .infinity numeric 0 ∧
    Get call numeric 0 (varKey "Number") (.object 0) 1 (.normal (.object 1),numeric) ∧
    Get call numeric 1 (varKey "POSITIVE_INFINITY") (.object 1) 1
      (.normal (.primitive Name.infinity.value),numeric) ∧
    NumberOps.isFinite Name.infinity.value = false ∧
    NumberOps.isNaN Name.infinity.value = false := by
  have d : infGlobal.own Name.infinity.key = some Name.infinity.fixed :=
    (Object.own_put_other _ (by decide +kernel : Name.infinity.key ≠ varKey "Number") _).trans
      (Object.own_put _ _ _)
  exact ⟨⟨_,rfl,d⟩,⟨_,.own (o:=infGlobal) rfl (Object.own_put _ _ _),.data⟩,
    ⟨_,.own (o:=number) rfl (Object.own_put _ _ _),.data⟩,rfl,rfl⟩

end JsProof.Test262.GlobalPrimitive
