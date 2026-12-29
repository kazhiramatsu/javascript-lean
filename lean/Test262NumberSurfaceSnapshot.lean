import Test262NumberSurfaceRealm

/-! Materialized data descriptors lack both accessor fields. Their
ordinary reads return undefined after consulting Object.prototype.
The helper probes run in the heap that retains this fresh descriptor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.NumberSurface
open Objects
open PrototypeGlobals (key)
open IntrinsicOwn (Part Reads Present)
open DescriptorScripts (V)

def Missing (h : Heap Unit) (j : ObjectId) (k : Key) :=
  Present h j k false ∧
  ∀ call, Get call h j k (.object j) 2 (.normal .undef,h)

theorem missing {k : Constant} {h : Heap Unit} {j : ObjectId}
    (snap : IntrinsicOwn.Fresh world h 0 j k.desc) (part : Part)
    (absent : IntrinsicOwn.contents k.desc part = none) : Missing h j part.key := by
  have blank := snap.preserves (show world.node 0 = some {} from rfl)
  have gone : (IntrinsicOwn.materialize 0 k.desc).own part.key = none := by
    rw [IntrinsicOwn.materialized,absent];rfl
  refine ⟨⟨_,snap.result,congrArg Option.isSome gone⟩,fun _ => ?_⟩
  exact ⟨_,.parent snap.result gone rfl (.missing blank rfl rfl),.absent⟩

def Snapshot (k : Constant) :=
  ∃ j t, IntrinsicOwn.getOwnDescriptor world k.holder 0 k.key = some (.normal (.object j),t) ∧
    IntrinsicOwn.Fresh world t 0 j k.desc ∧
    Missing t j Part.setter.key ∧ Missing t j Part.getter.key ∧
    Reads t j Part.value.key (.primitive (.number k.value)) ∧
    ∀ call, Constants.FrozenProbe call t k.holder k.key
      (.primitive (.number k.value)) (.primitive (.number k.trial))

theorem snapshot (k : Constant) : Snapshot k := by
  obtain ⟨o,node,own⟩ := present k
  obtain ⟨j,t,out,fresh⟩ := IntrinsicOwn.returned node own 0
  refine ⟨j,t,out,fresh,missing fresh .setter rfl,missing fresh .getter rfl,
    fresh.read (f := .value) rfl,fun call => ?_⟩
  apply Constants.frozen_probe call (fresh.preserves node) own
  intro eq
  exact different k (Values.Datum.number.inj (Objects.Value.primitive.inj eq))

inductive Alias where
  | parseFloat | parseInt | nan
  deriving Repr, Lean.ToExpr, DecidableEq

def Alias.name : Alias → String
  | .parseFloat => "parseFloat"
  | .parseInt => "parseInt"
  | .nan => "NaN"

def Alias.value : Alias → V
  | .parseFloat => .object 4
  | .parseInt => .object 5
  | .nan => .primitive (.number .nan)

def Alias.mutable : Alias → Bool
  | .nan => false
  | .parseFloat | .parseInt => true

def Alias.key (a : Alias) := PrototypeGlobals.key a.name

theorem linked (a : Alias) :
    Reads world number a.key a.value ∧ Reads world global a.key a.value := by
  cases a <;> constructor <;> intro call <;> exact get_iff.mpr rfl

def CheckedAlias (a : Alias) :=
  Reads world number a.key a.value ∧ Reads world global a.key a.value ∧
  (if a.mutable then ∀ call, ∃ final, Properties.Probed call world number a.key a.value
      (.primitive (.text (Assignments.ascii "unlikelyValue"))) true final
   else Inspected .nan)

theorem checked_alias (a : Alias) : CheckedAlias a := by
  refine ⟨(linked a).1,(linked a).2,?_⟩
  cases a with
  | nan => exact inspected .nan
  | parseFloat | parseInt =>
    rw [Alias.mutable,ite_eq_left rfl]
    intro call
    apply Properties.probed call (show world.node number = some constructorNode from rfl) rfl
    intro eq;cases eq

end JsProof.Test262.NumberSurface
