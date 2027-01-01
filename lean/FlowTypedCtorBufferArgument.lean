import FlowTypedCtorBufferHook

/-!
Passing undefined as a length skips conversion. As a byte offset
it instead gives zero. On every path the preceding conversion can
change the buffer state seen by the following one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBufferComposition
open Objects TypedArrays Flow.Linear TypedCtorBuffer
open TypedArrayFamily (Features Factory Visits address)
open TypedArrayStates (bufferId targetId)
open TypedArrays.Region (Fault Constructed)
open TypedRegionComposition (Answer)
open DataViewFlow (Trace)
variable {host : Bool} {s t u : State} {e : Element} {b : Backing} {c : Call}
  {q : Claim} {out : Answer} {x : Check} {xs ys : List Check} {p : TypedCtorBuffer.Program}
  {strict : Bool}


def convert (e : Element) : Argument → TypedRegionComposition.Index State
  | .missing | .undef => .done (.ok 0)
  | .number n => .done (DataViews.toIndex n)
  | .units n => .done (DataViews.toIndex (.ofNat (n * e.bytes)))
  | .symbol => .done (.error .typeError)
  | .throwing => converted none
  | .detach wide => converted (some (widthOf e wide))

theorem convert_eq (e : Element) (a : Argument) :
    DataViewFlow.Converts (convert e a) (a.coerce e) := by
  intro s
  cases a with
  | units => rw [Argument.coerce,index_same]; rfl
  | throwing => exact thrown s
  | detach => exact called s _
  | _ => rfl

theorem convert_iff {a : Argument} {result : Except DataViews.Error Nat} :
    Trace (convert e a) s result t ↔ Coerced e s a (result,t) := by
  rw [Trace,trace_iff,convert_eq,Option.some.injEq,coerce_iff]

def count (e : Element) : Argument → Option (TypedRegionComposition.Index State)
  | .missing | .undef => none
  | a => some (convert e a)

def steps (e : Element) (c : Call) : TypedRegionComposition.Steps State :=
  ⟨convert e c.offset,count e c.count⟩

theorem conversions (e : Element) (c : Call) (b : Backing) :
    TypedRegionComposition.Implements (steps e c) (c.input e b) := by
  refine ⟨convert_eq e c.offset,?_⟩
  change TypedRegionComposition.CountStep (count e c.count) (c.count.count e)
  cases c.count with
  | missing | undef => trivial
  | number n => exact convert_eq e (.number n)
  | units n => exact convert_eq e (.units n)
  | symbol => exact convert_eq e .symbol
  | throwing => exact convert_eq e .throwing
  | detach w => exact convert_eq e (.detach w)

def create (e : Element) (b : Backing) (c : Call) : Code State Answer :=
  TypedRegionComposition.construct (c.input e b) targetId (steps e c)

theorem create_iff :
    Trace (create e b c) s out t ↔ Constructed (c.input e b) targetId s (out,t) :=
  TypedRegionComposition.construct_iff (conversions _ _ _)

end JsProof.Test262.TypedCtorBufferComposition
