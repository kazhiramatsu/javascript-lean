import FlowResizeAtObserve

/-! Entry validation on the actual backing block is equivalent to
the length-presence check at the current logical buffer size. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAt
open IteratorResizeCallback (Memory concrete)
open IteratorResize (Buffer Region Image owner)
open IteratorSearch (Edit argument start closure update inert)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open GeneratorMeta (V)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate)
open Objects.Assign (lengthKey indexKey)
open Values (Datum Number)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s : Buffer} {r : Region} {b : Block}
  {h t : Memory} {i n : Nat} {v : V} {x : Number}
open IteratorAt (Context plain Shrink)
open IteratorRegrow (Views)
open IteratorResizeCallback (cells normalize emitted)
open TypedArrayResize (format)
open Objects.TypedArrays.Relative (CheckedAt)
open Objects.ArrayRange (index)
variable {a : Context} {vs : Views} {c : Shrink} {result : Objects.Completion V}
open TypedArrayFactoryComposition (required)

def inspect (r : Region) (s : Buffer) (x : Number) : Option Datum → Code Unit Unit
  | none => require (r.length s.size = none) (.done ())
  | some wanted => require (r.length s.size ≠ none) (logical r s x wanted)

theorem inspected {d : Option Datum} (image : Image e le s b)
    (ok : Returned r e le b x d) : Trace (inspect r s x d) () () () := by
  cases d with
  | none =>
    rw [inspect,required]
    refine ⟨?_,Flow.VM.execution_iff.mpr .done⟩
    cases len : r.length s.size with
    | none => rfl
    | some =>
      have impossible := ResizeStable.validate_iff.mp ok.1
      rw [TypedRABCallback.validated,TypedSpeciesDefault.valid_result ((IteratorResize.measured image).trans len)] at impossible
      cases impossible
  | some y =>
    obtain ⟨valid,v,ran,seen⟩ := ok
    rw [inspect,required,logical_iff]
    refine ⟨?_,Option.some.inj ((typed_result image ran).symm.trans seen)⟩
    intro none
    have impossible := ResizeStable.validate_iff.mp valid
    rw [(TypedRABStable.invalid image none).2] at impossible
    cases impossible

def directLens (vs : Views) : ResizeSequence.Lens (TypedRABAt.engine vs) where
  code _ s q := inspect (vs.get q.view) s q.relative q.answer
  inspect := Checked vs
  realizes := checked_iff
  runs := by
    rintro _ _ _ _ _ image ⟨_,_,_,seen⟩
    exact inspected image seen

end JsProof.Test262.ResizeAt
