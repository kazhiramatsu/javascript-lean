import FlowArrayFromDDASetup

/-! The constructor is a supplied intrinsic. It is called without a
length only after the method lookup. The projection does not model the
array-like fallback. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAFromComposition
open Flow (Runs)
open Flow.Linear (machine Code effect isolate insist fetch)
open Objects (ObjectId)
open Objects.TypedArrays (Element)
open Objects.Iteration
open HTMLDDAGetMethod (World Trace hostId tag getter initial)
open HTMLDDAIterator (ops call iteratorKey after)
open HTMLDDAFrom
open GeneratorMeta (key)
open TypedArrayFamily (Family Factory Features)

def arrayContext (ctor : ObjectId) : ArrayFrom.Context where
  constructor := .object ctor
  items := .object src
  symbol := Symbols.Constant.iterator.id

def allocate : Flow.FromPlan.Construct Trace
  | .object _,none => fetch (Objects.Arrays.literal (some arrayProto) []) fun obj =>
      .read fun h => let (i,t) := h.allocate obj
                    .write t (.done (.normal i))
  | _,_ => .blocked "unsupported constructor arguments"

def create (h : World) : Objects.Value → Option Nat → Option (Objects.Outcome Trace ObjectId)
  | .object _,none => do
    let obj ← Objects.Arrays.literal (some arrayProto) []
    let (i,t) := h.allocate obj
    return (.normal i,t)
  | _,_ => none

def port := Flow.FromPlan.target ops allocate True

def methods : ArrayFrom.Ops Trace :=
  ⟨ops,ArrayFrom.lengthOf ops,create,ArrayFrom.arrayDefine,ArrayFrom.arrayLength⟩

theorem models : Flow.FromPlan.Models port methods := by
  refine Flow.FromPlan.models ops allocate True create ?_
  intro c size h
  cases c <;> cases size <;> rfl

def ArrayFailure (ctor : ObjectId) (t : World) :=
  Flow.FromPlan.Bounded port (arrayContext ctor) methods 6 assigned .start
    ⟨.openIterator,.typeError,t⟩

theorem array_iff {ctor : ObjectId} {t : World} :
    ArrayFailure ctor t ↔ t = after emptyResult src := by
  rw [ArrayFailure,Flow.FromPlan.bounded_iff models]
  have run : ArrayFrom.run (arrayContext ctor) methods 6 assigned .start =
      some ⟨.openIterator,.typeError,after emptyResult src⟩ := rfl
  rw [run]
  constructor
  · intro h; cases h; rfl
  · intro h; cases h; rfl

theorem array_failed_iff {ctor : ObjectId} {t : World} :
    ArrayFailure ctor t ↔ Failed assigned .array t := by
  rw [array_iff]
  constructor
  · rintro rfl; exact array_error
  · rintro ⟨_,_,_,run⟩
    have known : HTMLDDAFrom.run .array assigned = some (.typeError,after emptyResult src) := rfl
    rw [known] at run
    cases run
    rfl

end JsProof.Test262.HTMLDDAFromComposition
