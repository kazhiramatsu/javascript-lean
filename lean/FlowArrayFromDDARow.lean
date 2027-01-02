import FlowArrayFromDDATyped
import FlowSeries
import FlowLinearGuard

/-! Each constructor visit re-enters the failing method. Pass only the
accumulated call log to the next visit. The typed run above forces the
whole object table to be unchanged, including across repeated calls. -/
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
open Objects.TypedArrays
open Flow.Linear (require require_iff)
open Flow.Series (compile)

structure Targets where
  constructor : Factory → Element → ObjectId
  operations : Factory → Element → Static.Ops Trace

def visit (z : Targets) (f : Factory) (k : Element) : Code Trace Unit :=
  require (Family.numeric.contains k = true) <| .read fun log =>
    (isolate (withLog log) (typed (z.constructor f k) (z.operations f k))).bind fun
    | ((.openIt,.typeError),h) => .write h.extra (.done ())
    | _ => .blocked "method must return a non-object"

def roster (z : Targets) (half : Bool) (fs : List Factory) : Code Trace Unit :=
  compile (fun f => compile (visit z f) (Family.numeric.elements half)) fs

variable {z : Targets} {f : Factory} {k : Element} {half : Bool}
  {ks : List Element} {fs : List Factory} {a b : Trace}

theorem visit_iff : Runs machine (visit z f k) a () b ↔
    Family.numeric.contains k = true ∧ Failed (withLog a) .typed (withLog b) := by
  rw [visit,require_iff,Runs.read_iff,Runs.bind_iff]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨⟨⟨whereAt,status⟩,t⟩,mid,first,done⟩
    obtain ⟨one,rfl⟩ := Flow.Linear.isolate_iff.mp first
    obtain ⟨rfl,rfl,rfl⟩ := typed_iff.mp one
    dsimp only at done
    rw [Runs.write_iff,Runs.done_iff] at done
    have eq : a ++ [event] = b := done.2
    rw [← eq]
    exact typed_error _
  · intro failed
    have one := (typed_failed_iff (ctor:=z.constructor f k) (rest:=z.operations f k)).mpr failed
    exact ⟨_,a,Flow.Linear.isolate_iff.mpr ⟨one,rfl⟩,.write .done⟩

theorem row_iff : Runs machine (compile (visit z f) ks) a () b ↔ Row ks a b := by
  induction ks generalizing a with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · rintro rfl; exact .nil
    · intro run; cases run; rfl
  | cons k ks ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,one,rest⟩
      exact .more (visit_iff.mp one).1 (visit_iff.mp one).2 (ih.mp rest)
    · intro run
      cases run with
      | more admitted one rest => exact ⟨_,visit_iff.mpr ⟨admitted,one⟩,ih.mpr rest⟩

theorem roster_iff : Runs machine (roster z half fs) a () b ↔ Visits half fs a b := by
  induction fs generalizing a with
  | nil =>
    rw [roster,Flow.Series.empty]
    constructor
    · rintro rfl; exact .nil
    · intro run; cases run; rfl
  | cons f fs ih =>
    rw [roster,Flow.Series.cons]
    constructor
    · rintro ⟨mid,one,rest⟩
      exact .more (row_iff.mp one) (ih.mp rest)
    · intro run
      cases run with
      | more one rest => exact ⟨_,row_iff.mpr one,ih.mpr rest⟩

theorem append {left right : List Factory} :
    Runs machine (roster z half (left ++ right)) a () b ↔
      ∃ mid, Runs machine (roster z half left) a () mid ∧
        Runs machine (roster z half right) mid () b :=
  Flow.Series.append

end JsProof.Test262.HTMLDDAFromComposition
