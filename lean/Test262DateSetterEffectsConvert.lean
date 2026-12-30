import Test262DateSetterEffectsScope

/-! A resolved valueOf body writes one register and falls through.
ToPrimitive with the Number preference observes undefined, then
ToNumber yields NaN on the heap that includes the write. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096
open Conversion (Attempts)
open Conversion.Exotic (FromObject)

def inert : Calls Registers := fun _ _ _ h => (.typeError,h)

def body (h : Heap Registers) (x : Assignment) :=
  {h with extra:=record h.extra x}

def operations (env : Scope) : Conversion.Operations Registers where
  get h i k := Objects.get inert h i k (.object i) 2
  callable _ v := match v with
    | .object f => (env f).isSome
    | _ => false
  call h fn self args := do
    let .object f := fn | none
    let (i,x) ← env f
    guard (self = .object i ∧ args = [])
    return (.normal .undef,body h x)

def strings (env : Scope) : Strings.Ops Registers :=
  ⟨⟨fun _ => none,fun _ => none,fun _ => none⟩,operations env,0,fun _ _ => none⟩

def coerce (env : Scope) (v : V) (w : W) : Option (Objects.Completion Epoch × W) := do
  let (.normal .nan,h) ← Strings.toNumber (strings env) w.heap v | none
  return (.normal .invalid,{w with heap:=h})

structure Coerced (env : Scope) (w : W) (i : ObjectId) (x : Assignment) : Prop where
  primitive : FromObject (operations env) 0 w.heap i (some .number)
    (.normal .undef,body w.heap x)
  converted : Strings.toNumber (strings env) w.heap (.object i) =
    some (.normal .nan,body w.heap x)
  step : coerce env (.object i) w = some (.normal .invalid,replace w (record w.heap.extra x))

theorem coerced {w env i x} (live : Active w) (cb : Callback w env i x) :
    Coerced env w i x := by
  obtain ⟨f,receiver,_,_,_,registered⟩ := cb
  have skipped : (operations env).get w.heap i (.symbol 0) = some (.normal .undef,w.heap) :=
    get_iff.mp ⟨_,Search.parent receiver rfl rfl (.missing live.parent rfl rfl),.absent⟩
  have got : (operations env).get w.heap i Conversion.valueOfKey =
      some (.normal (.object f),w.heap) :=
    get_iff.mp ⟨_,Search.own receiver (Object.own_put _ _ _),.data⟩
  have callable : (operations env).callable w.heap (.object f) = true := by
    change (env f).isSome = true
    rw [registered];rfl
  have called : (operations env).call w.heap (.object f) (.object i) [] =
      some (.normal .undef,body w.heap x) := by
    unfold operations
    dsimp only
    rw [registered]
    dsimp only [Bind.bind,Option.bind]
    rw [show (guard ((Objects.Value.object i = Objects.Value.object i) ∧ ([] : List V) = []) : Option Unit) =
      some () from by unfold guard;rw [ite_eq_left ⟨rfl,rfl⟩];rfl]
    rfl
  have attempt : Attempts (operations env) w.heap i Conversion.valueOfKey
      (.normal (some .undef),body w.heap x) :=
    .called (out:=(.normal .undef,body w.heap x)) got callable called
  have fallback : FromObject (operations env) 0 w.heap i (some .number)
      (.normal .undef,body w.heap x) := .fallback skipped rfl (.immediate attempt)
  have num : Strings.toNumber (strings env) w.heap (.object i) =
      some (.normal .nan,body w.heap x) :=
    Strings.coerce_iff.mpr (.value (x:=.undef) fallback rfl)
  refine ⟨fallback,num,?_⟩
  rw [coerce,num];rfl

theorem nan_arg (env : Scope) (w : W) :
    Strings.toNumber (strings env) w.heap nan = some (.normal .nan,w.heap) ∧
      coerce env nan w = some (.normal .invalid,w) := ⟨rfl,rfl⟩

end JsProof.Test262.DateSetterEffects
