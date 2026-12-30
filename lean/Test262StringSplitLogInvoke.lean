import Test262StringSplitLogArguments
import ObjectToPrimitiveLaws

/-! Resolve the two methods dynamically. Each call pushes a string
before returning the configured primitive value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitLog
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplitInputs (global Allocated allocate allocated)
open StringSplit (splitKey splitFn)
open StringSplitOrder (uint)
open Conversion (Hint)

def select (s : Sites) (v : Objects.Value) : Option Hint :=
  if v = .object s.delimiter.fn then some .string
  else if v = .object s.bound.fn then some .number else none

def invoke (p : Program) (s : Sites) (h : World) (f recv : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let a ← select s f
  guard (recv = .object (s.atHint a).owner ∧ args = [])
  let t ← push p.name s.log (p.note a) h
  return (.normal (.primitive (p.answer a)),t)

def ops (p : Program) (s : Sites) : Strings.Ops State :=
  {StringCalls.ops with
    conversion.callable := fun h v => (select s v).isSome || StringCalls.ops.conversion.callable h v
    conversion.call := invoke p s}

theorem selected {s : Sites} (ne : s.delimiter.fn ≠ s.bound.fn) (a : Hint) :
    select s (.object (s.atHint a).fn) = some a := by
  cases a with
  | string => rw [select,Sites.atHint,ite_eq_left rfl]
  | number =>
    have diff : Objects.Value.object (s.atHint .number).fn ≠ .object s.delimiter.fn :=
      fun eq => ne (Objects.Value.object.inj eq).symm
    rw [select,ite_eq_right diff,Sites.atHint,ite_eq_left rfl]

theorem invoked {s : Sites} {p : Program} (ne : s.delimiter.fn ≠ s.bound.fn) (a : Hint)
    (done : push p.name s.log (p.note a) h = some t) :
    (ops p s).conversion.callable h (.object (s.atHint a).fn) = true ∧
    (ops p s).conversion.call h (.object (s.atHint a).fn) (.object (s.atHint a).owner) [] =
      some (.normal (.primitive (p.answer a)),t) := by
  unfold ops
  dsimp only
  rw [invoke,selected ne a]
  refine ⟨rfl,Assign.bind_some_iff.mpr ⟨a,rfl,?_⟩⟩
  refine Assign.bind_some_iff.mpr ⟨(),?_,Assign.bind_some_iff.mpr ⟨t,done,rfl⟩⟩
  unfold guard
  rw [ite_eq_left (And.intro rfl rfl)]
  rfl

end JsProof.Test262.StringSplitLog
