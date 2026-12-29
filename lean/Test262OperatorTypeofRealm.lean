import Test262OperatorTypeofProxy
import Test262ObjectBoxEval
import Test262DynamicFunctionSyntax
import Test262BigIntConversionCast

/-!
Model the projections needed by typeof. Intrinsic names resolve through global data descriptors. BigInt conversion and Object boxing are independent operations. The empty Function constructor uses the standard source separation, compilation and function allocation rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorTypeof
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open IntrinsicType (typeOf)
open AnnexProperty (allowed permit)

open ObjectBox (Brand World)
open AccessorCatalogue (resolve Resolved)
open Objects.DynamicFunction (separate)

/-- A projection of the pristine global object. ObjectBox owns the first
twenty-two nodes and records actual allocated wrappers and functions. -/
def global : ObjectId := 22

def aliases : Object :=
  {prototype := some 0,
   properties := Brand.all.map (fun b => hidden b.label (.object b.ctor) true) ++
    [hidden "Math" (.object 23) true,hidden "Reflect" (.object 24) true,
     hidden "Date" (.object 28) true,hidden "Error" (.object 29) true,
     hidden "RegExp" (.object 30) true,hidden "parseInt" (.object 32) true,
     AccessorCatalogue.constant "NaN" .nan,AccessorCatalogue.constant "Infinity" .posInfinity]}

def math : Object :=
  {prototype := some 0,properties := [hidden "exp" (.object 31) true,
    AccessorCatalogue.constant "PI" Constants.Positive.pi.value]}

def proto (i : ObjectId) : Object :=
  {prototype := some 0, properties := [hidden "constructor" (.object i) true]}

def initial : World :=
  {ObjectBox.initial with nodes := ObjectBox.initial.nodes ++
    [aliases,math,{prototype := some 0},proto 28,proto 29,proto 30,
     fn 6 "Date" 7 [link 25 false],fn 6 "Error" 1 [link 26 false],
     fn 6 "RegExp" 2 [link 27 false],fn 6 "exp" 1,fn 6 "parseInt" 2]}

def calls (h : World) (i : ObjectId) := ObjectBox.callable h i || (28 ≤ i && i < 33)

theorem home (b : Brand) :
    Resolved initial global (.global b.label) (.object b.ctor) ∧
    calls initial b.ctor = true ∧
    Resolved initial global (.field b.label "prototype") (.object b.prototype) := by
  cases b <;> exact ⟨AccessorCatalogue.resolve_iff.mp rfl,rfl,AccessorCatalogue.resolve_iff.mp rfl⟩

theorem selected :
    Resolved initial global (.field "Math" "exp") (.object 31) ∧
    Resolved initial global (.global "parseInt") (.object 32) ∧
    Resolved initial global (.global "Reflect") (.object 24) ∧
    calls initial 31 = true ∧ calls initial 32 = true ∧ calls initial 24 = false :=
  ⟨AccessorCatalogue.resolve_iff.mp rfl,AccessorCatalogue.resolve_iff.mp rfl,
   AccessorCatalogue.resolve_iff.mp rfl,rfl,rfl,rfl⟩

inductive Big where
  | literal (n : Nat)
  | fromBig (n : Nat)
  | fromNumber (n : Nat)
  deriving Lean.ToExpr

def Big.value : Big → Option V
  | .literal n => some (.primitive (.big n))
  | .fromBig n => do
    let .value z ← BigIntConversion.invoke (.primitive (.big n)) | none
    pure (.primitive (.big z))
  | .fromNumber n => do
    let .value z ← BigIntConversion.invoke (num n) | none
    pure (.primitive (.big z))

theorem fromBig (n : Nat) :
    BigIntConversion.Called (.primitive (.big n)) (.value n) ∧
    (Big.fromBig n).value = (Big.literal n).value :=
  ⟨BigIntConversion.called_iff.mp rfl,rfl⟩

theorem fromNumber {n : Nat} {z : Int} :
    (Big.fromNumber n).value = some (.primitive (.big z)) ↔
    NumberOps.Exact (.number (.ofNat n)) z := by
  constructor
  · intro ok
    obtain ⟨result,converted,ok⟩ := unpack ok
    cases result <;> cases ok
    exact BigIntConversion.exact_iff.mp (Option.some.inj converted)
  · intro exactNumber
    have done : BigIntConversion.invoke (num n) = some (.value z) :=
      congrArg some (BigIntConversion.exact_iff.mpr exactNumber)
    exact repack done rfl

def big (h : World) (b : Big) (wrap : Bool) : Option (V × World) := do
  let v ← b.value
  if wrap then ObjectBox.applyObject h .call v else pure (v,h)

theorem boxed {h b v t} : big h b true = some (v,t) ↔
    ∃ u, b.value = some u ∧ ObjectBox.Applied h .call u v t := by
  constructor
  · intro ok
    obtain ⟨u,converted,ok⟩ := unpack ok
    exact ⟨u,converted,ObjectBox.apply_iff.mp ok⟩
  · rintro ⟨u,converted,boxed⟩
    exact repack converted (ObjectBox.apply_iff.mpr boxed)

/-- Both zero-argument forms have Function as the effective NewTarget.
No user source text becomes dynamically compiled code in this profile. -/
def compile (h : World) (newTarget : Bool) : Option (V × World) := do
  let .object active ← resolve h global (.global "Function") | none
  let supplied := if newTarget then some active else none
  guard (supplied.getD active = Brand.function.ctor)
  let .function ⟨[],.implicit⟩ ← DynamicFunction.compile (separate []) | none
  pure (ObjectBox.generated h .undef)

theorem both_forms :
    compile initial true = some (ObjectBox.generated initial .undef) ∧
    compile initial false = some (ObjectBox.generated initial .undef) := ⟨rfl,rfl⟩

theorem empty_body :
    DynamicFunction.compile (separate []) = some (.function ⟨[],.implicit⟩) := rfl

theorem generated (h : World) :
    let (v,t) := ObjectBox.generated h .undef
    typeOf (calls t) v = str "function" ∧ h.node h.nodes.length = none ∧
      t.nodes.length = h.nodes.length + 2 := by
  have typed :
      (calls (ObjectBox.generated h .undef).2 h.nodes.length) = true := by
    have hit : ObjectBox.functionResult (ObjectBox.generated h .undef).2 h.nodes.length =
        some .undef := by
      let j := h.nodes.length
      change (((j,Objects.Value.undef)::h.extra.functions).find? (fun p => p.1 == j)).map Prod.snd = _
      rw [List.find?_cons]
      have yes : ((j,Objects.Value.undef).1 == j) = true := Nat.beq_refl j
      rw [yes]
      rfl
    rw [calls,ObjectBox.callable,hit]
    simp only [Option.isSome_some,Bool.or_true,Bool.true_or]
  refine ⟨?_,h.allocate_fresh {},?_⟩
  · change typeOf (calls (ObjectBox.generated h .undef).2) (.object h.nodes.length) = _
    rw [typeOf,typed]
    rfl
  · simp only [Objects.Heap.allocate,List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add]

end JsProof.Test262.OperatorTypeof
