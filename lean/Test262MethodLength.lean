import Test262Constructors
import NumberPrecision

/-! A §18 intrinsic method has a nonwritable, nonenumerable, configurable
length data property. The observable length laws quantify over every
ordinary receiver layout with that entry, even with inherited keys.
A separate three-node projection models absence of prototype along the
initial method, %Function.prototype% and %Object.prototype% chain. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MethodFacts
open Objects
open Values (Datum Text Number)
open Properties (Method Site Enumerates)

def lengthUnits : Text := [108,101,110,103,116,104]
def lengthKey := Key.string lengthUnits
def prototypeKey := Key.string [112,114,111,116,111,116,121,112,101]

def site (m : Method) : Site := ⟨m,.length⟩
def value (m : Method) := Objects.Value.primitive (.number (Number.ofNat m.length))
def desc (m : Method) := (site m).descriptor 2

theorem descriptor (m : Method) : desc m = .data (value m) false false true := rfl

def fn (m : Method) : Object :=
  {prototype := some 1,properties := [(lengthKey,desc m)]}

def functionBase : Object :=
  {prototype := some 0,properties := [(lengthKey,.data (.primitive (.number .posZero)) false false true)]}

def projection (m : Method) : Heap Unit := ⟨[{},functionBase,fn m],()⟩

theorem materialized (m : Method) :
    (projection m).node 2 = some (fn m) ∧ (fn m).own lengthKey = some (desc m) := ⟨rfl,rfl⟩

def NoPrototype (m : Method) :=
  ∀ call : Calls Unit, Get call (projection m) 2 prototypeKey (.object 2) 3
    (.normal .undef,projection m)

theorem no_prototype (m : Method) : NoPrototype m := fun _ =>
  ⟨none,.parent (o:=fn m) (j:=1) rfl rfl rfl
    (.parent (o:=functionBase) (j:=0) rfl rfl rfl (.missing (o:={}) rfl rfl rfl)),.absent⟩

variable {S : Type} {h : Heap S} {o : Object} {i : ObjectId} {m : Method}

theorem read_length (hit : h.node i = some o) (own : o.own lengthKey = some (desc m))
    (call : Calls S) : Get call h i lengthKey (.object i) 1 (.normal (value m),h) :=
  ⟨_,.own hit own,.data⟩

theorem length_exact (small : m.length ≤ 2^53) :
    (Number.ofNat m.length).finiteUnits = some (false,m.length*2^1074) :=
  Number.natural_exact small

def visits : List Key → Nat
  | [] => 0
  | k :: ks => if k = lengthKey then visits ks + 1 else visits ks

theorem excluded (hit : h.node i = some o) (own : o.own lengthKey = some (desc m)) :
    ¬Enumerates h i lengthKey :=
  Properties.hidden (old:=value m) (w:=false) hit own

theorem count_zero (hit : h.node i = some o) (own : o.own lengthKey = some (desc m))
    (ks : List Key) (valid : ∀ k, k ∈ ks → Enumerates h i k) : visits ks = 0 := by
  induction ks with
  | nil => rfl
  | cons key keys ih =>
    have notLength : key ≠ lengthKey := by
      intro eq
      cases eq
      exact excluded hit own (valid _ (.head _))
    rw [visits,ite_eq_right notLength]
    exact ih (fun k member => valid k (.tail _ member))

def Readonly (m : Method) : Prop :=
  ∀ (S : Type) (h : Heap S) (i : ObjectId) (o : Object) (call : Calls S) (trial : ObjectId),
    h.node i = some o → o.own lengthKey = some (desc m) →
      Get call h i lengthKey (.object i) 1 (.normal (value m),h) ∧
      Properties.WriteProbe call h i lengthKey (value m) (.object trial) false h ∧
      Harness.strict (.number (Number.ofNat m.length)) (.number (Number.ofNat m.length)) = true

theorem unchanged (m : Method) : Readonly m := by
  intro S h i o call trial hit own
  have read := read_length hit own call
  refine ⟨read,⟨h,value m,⟨_,.own hit own,.readonly⟩,read,rfl,.inr ⟨rfl,rfl⟩⟩,?_⟩
  apply (Harness.self _).mpr
  intro eq
  exact Number.natural_not_nan _ (Datum.number.inj eq)

def Deleted (m : Method) : Prop :=
  ∀ (S : Type) (h : Heap S) (i : ObjectId) (o : Object),
    h.node i = some o → o.own lengthKey = some (desc m) →
      Properties.delete h i lengthKey = some (.normal true,h.setNode i (o.erase lengthKey)) ∧
      (h.setNode i (o.erase lengthKey)).node i = some (o.erase lengthKey) ∧
      (o.erase lengthKey).own lengthKey = none

theorem deleted (m : Method) : Deleted m := fun _ _ _ _ hit own =>
  Properties.delete_present hit own rfl

def Hidden (m : Method) : Prop :=
  ∀ (S : Type) (h : Heap S) (i : ObjectId) (o : Object),
    h.node i = some o → o.own lengthKey = some (desc m) →
    (desc m).enumerable = false ∧ ¬Enumerates h i lengthKey ∧
      ∀ ks, (∀ k, k ∈ ks → Enumerates h i k) → visits ks = 0

theorem hidden (m : Method) : Hidden m := fun _ _ _ _ hit own =>
  ⟨rfl,excluded hit own,count_zero hit own⟩

end JsProof.Test262.MethodFacts
