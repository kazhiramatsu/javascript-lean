import ObjectIteratorDirect

/-!
GetIteratorFlattenable (§7.4.5) with reject-primitives, used by flatMap.
The fallback on missing or null @@iterator captures the receiver's own
next. Method acquisition and invocation preserve their own heaps and
cannot be mistaken for the fallback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

variable {S : Type}

def requireObject : Outcome S Value → Outcome S ObjectId
  | (.typeError,t) => (.typeError,t)
  | (.throwValue e,t) => (.throwValue e,t)
  | (.normal (.object i),t) => (.normal i,t)
  | (.normal _,t) => (.typeError,t)

def openMethod (ops : Hooks S) (self : ObjectId) : Outcome S Value → Outcome S ObjectId
  | (.normal (.primitive .null),h) | (.normal (.primitive .undef),h) => (.normal self,h)
  | (.normal v,h) => requireObject (Keyed.Constructor.call ops h self [] v)
  | (.typeError,h) => (.typeError,h)
  | (.throwValue err,h) => (.throwValue err,h)

def openDirect (ops : Hooks S) (self : ObjectId) (got : Outcome S Value) :
    Option (Outcome S Record) :=
  (openMethod ops self got).bind (fun i t => direct ops t i)

def flattenable (ops : Hooks S) (h : Heap S) (iterator : SymbolId) :
    Value → Option (Outcome S Record)
  | .object i => do
    let prop ← get ops.call h i (.symbol iterator) (.object i) h.nodes.length
    openDirect ops i prop
  | _ => some (.typeError,h)

def Obtained (ops : Hooks S) (self : ObjectId) (got : Outcome S Value) (out : Outcome S Record) :=
  match openMethod ops self got with
  | (.normal i,t) => Captured ops t i out
  | (.typeError,h) => (Completion.typeError,h) = out
  | (.throwValue e,h) => (Completion.throwValue e,h) = out

inductive Flattened (ops : Hooks S) (h : Heap S) (iterator : SymbolId) :
    Value → Outcome S Record → Prop where
  | primitive : Flattened ops h iterator (.primitive p) (.typeError,h)
  | symbol : Flattened ops h iterator (.symbol k) (.typeError,h)
  | object (found : Get ops.call h i (.symbol iterator) (.object i) h.nodes.length got)
      (chosen : Obtained ops i got out) : Flattened ops h iterator (.object i) out

variable {ops : Hooks S} {h t : Heap S} {iterator : SymbolId} {v : Value}
  {i : ObjectId} {got : Outcome S Value} {out : Outcome S Record}

theorem open_direct_iff : openDirect ops i got = some out ↔ Obtained ops i got out := by
  unfold openDirect Obtained
  cases openMethod ops i got with
  | mk status u =>
    cases status with
    | normal => exact direct_iff
    | typeError | throwValue => exact ⟨Option.some.inj,congrArg some⟩

theorem flattenable_iff : flattenable ops h iterator v = some out ↔ Flattened ops h iterator v out := by
  constructor
  · intro ok
    cases v with
    | primitive => cases ok; exact .primitive
    | symbol => cases ok; exact .symbol
    | object =>
      obtain ⟨_,read,opened⟩ := Assign.bind_some_iff.mp ok
      exact .object (get_iff.mpr read) (open_direct_iff.mp opened)
  · intro flat
    cases flat with
    | primitive | symbol => rfl
    | object found chosen =>
      rw [flattenable,get_iff.mp found]
      exact open_direct_iff.mpr chosen

theorem plain_fallback (absent : Get ops.call h i (.symbol iterator) (.object i)
    h.nodes.length (.normal .undef,t)) :
    flattenable ops h iterator (.object i) = direct ops t i := by
  rw [flattenable,get_iff.mp absent]
  rfl

theorem iterable_supplied {fn j u}
    (found : Get ops.call h i (.symbol iterator) (.object i) h.nodes.length (.normal (.object fn),t))
    (valid : ops.callable t fn = true)
    (called : ops.call fn (.object i) [] t = (.normal (.object j),u)) :
    flattenable ops h iterator (.object i) = direct ops u j := by
  rw [flattenable,get_iff.mp found]
  change openDirect ops i (.normal (.object fn),t) = _
  rw [openDirect,openMethod,Keyed.Constructor.call,ite_eq_left valid,called]
  · rfl
  all_goals intro bad; cases bad

theorem primitive_string_rejected (s : Text) :
    flattenable ops h iterator (.primitive (.text s)) = some (.typeError,h) := rfl

end JsProof.Objects.Iteration
