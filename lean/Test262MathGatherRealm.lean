import Test262MathGatherMath
import Test262NumberHooksEffects
import Test262GeneratorMetaRealm
import Test262Reflexivity

/-!
An inherited ordinary conversion, a counting valueOf and a throwing valueOf are separate projections. Method calls receive the actual object and no arguments. Falling off the counting method returns undefined, which converts to NaN. The throw allocates a fresh instance with the harness constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathGather
open JsProof.Values JsProof.Objects
open GeneratorMeta (World key hidden fn num)

def poisonCall : Calls Unit := fun _ _ _ h => (.typeError,h)

def initial (f : Family) : World :=
  {helpers := .property
   slots := [(2,.plain),(3,.builtIn)]
   heap := ⟨[{},fn 0 "" 0,
     {prototype:=some 0,properties:=[hidden f.name (.object 3) true]},fn 1 f.name 2],()⟩}

structure Signature (f : Family) : Prop where
  method : Get poisonCall (initial f).heap 2 (key f.name) (.object 2) 1
    (.normal (.object 3),(initial f).heap)
  function : (initial f).typeof (.object 3) = "function"
  length : Get poisonCall (initial f).heap 3 (key "length") (.object 3) 1
    (.normal (num 2),(initial f).heap)
  numeric : (initial f).typeof (num 2) = "number"
  defined : (initial f).typeof (num 2) ≠ "undefined"

theorem signature (f : Family) : Signature f := by
  refine ⟨get_iff.mpr ?_,rfl,get_iff.mpr ?_,rfl,(by change ("number" : String) ≠ "undefined"; decide)⟩
  · cases f with
    | extreme g => cases g <;> rfl
    | hypot => rfl
  · rfl

/-- Plain objects have no conversion hooks of their own. -/
def ordinary := NumberHooks.initial {} {}

theorem plain (g : Bool) :
    ∃ u, Called (NumberHooks.ops .left {}) (.extreme g) ordinary [.object 8] (.normal .nan,u) ∧
      u.extra = [⟨.left,.baseValue⟩,⟨.left,.baseString⟩] ∧ u.nodes = ordinary.nodes :=
  ⟨NumberHooks.record .left .baseString (NumberHooks.record .left .baseValue ordinary),extreme_nan (.more (one_iff.mp rfl) .nil) (.head _) g,rfl,rfl⟩

inductive Action where
  | abort | increment
  deriving Repr, DecidableEq

structure Effects where
  counter : Number
  calls : List Action

abbrev Memory := Heap Effects

def receiver (i : Nat) :=
  NumberHooks.empty.put Conversion.valueOfKey (.fresh (.object i))

def base : Memory :=
  ⟨[NumberHooks.root,NumberHooks.empty,NumberHooks.empty,
    NumberHooks.errProto 4,NumberHooks.errCtor 3,receiver 6,NumberHooks.empty,
    receiver 8,NumberHooks.empty],⟨.posZero,[]⟩⟩

def failed (h : Memory) :=
  ({h with extra:={h.extra with calls:=h.extra.calls ++ [Action.abort]}}.allocate
    NumberHooks.harnessError).2

def bumped (h : Memory) (n : Number) : Memory :=
  {h with extra:=⟨n,h.extra.calls ++ [Action.increment]⟩}

def inert : Calls Effects := fun _ _ _ h => (.typeError,h)

def hooks : Conversion.Operations Effects where
  get h i k := Objects.get inert h i k (.object i) h.nodes.length
  callable _ f := decide (f = .object 6 ∨ f = .object 8)
  call h f self args := do
    guard args.isEmpty
    if f = .object 6 ∧ self = .object 5 then
      return (.throwValue (.object h.nodes.length),failed h)
    guard (f = .object 8 ∧ self = .object 7)
    let n ← Compound.ArithmeticNumber.sum h.extra.counter (.ofNat 1)
    return (.normal .undef,bumped h n)

def ops : Strings.Ops Effects where
  codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩
  conversion := hooks
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

def after := bumped base (.ofNat 1)

theorem incremented :
    One ops base (.object 7) (.normal .nan,after) ∧
    after.extra.counter = .ofNat 1 ∧ after.extra.calls = [.increment] ∧
    after.nodes = base.nodes := by
  refine ⟨one_iff.mp ?_,rfl,rfl,rfl⟩
  kernel_rfl

theorem counted (g : Bool) :
    Called ops (.extreme g) base [.primitive (.number .nan),.object 7] (.normal .nan,after) :=
  extreme_nan (.more (one_iff.mp rfl) (.more incremented.1 .nil)) (.head _) g

def thrown := failed base

theorem aborted :
    One ops base (.object 5) (.throwValue (.object 9),thrown) ∧
    base.node 9 = none ∧ thrown.node 9 = some NumberHooks.harnessError ∧
    Get inert thrown 9 NumberHooks.constructorKey (.object 9) 2 (.normal (.object 4),thrown) ∧
    thrown.extra.calls = [.abort] ∧ thrown.extra.counter = .posZero :=
  ⟨one_iff.mp rfl,rfl,rfl,get_iff.mpr rfl,rfl,rfl⟩

theorem stops (f : Family) (before : List Number) (later : List Val) :
    Called ops f base (values before ++ .object 5 :: later) (.throwValue (.object 9),thrown) :=
  .thrown (.thrown (numbers ops base before) aborted.1)

end JsProof.Test262.MathGather
