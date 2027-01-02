import ObjectTypedRelative
import FlowClassSearchMethods

/-! A shared computed lookup for Array.prototype.at and typed arrays.
Absent indices skip the Get. A typed receiver captures its supplied
length before coercion, and an invalid one skips coercion entirely. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.RelativeAt
open Objects
open ArraySearch (Offset)
open ArrayRange (index)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {m : IndexSearch.Methods S Q R} {ops : ArraySearch.Ops S}

def lookup (m : IndexSearch.Methods S Q R) (i n : Nat) (off : Offset) :
    Code S Q R Objects.Value :=
  match index n off with
  | none => .done (.normal .undef)
  | some k => m.get i (Assign.indexKey k)

theorem lookup_iff
    (get : ∀ i k, Implements sys (m.get i k) (fun h => ops.get h i k)) (i n off) :
    Implements sys (lookup m i n off) (fun h => ArrayRange.At.lookup ops h i n off) := by
  unfold lookup ArrayRange.At.lookup
  cases index n off with
  | none => exact Implements.done _
  | some k => exact get _ _

def typed (m : IndexSearch.Methods S Q R) (size : Option Nat) (i : Nat) (arg : Objects.Value) :
    Code S Q R Objects.Value :=
  match size with
  | none => .done .typeError
  | some n => next (m.convert arg) (lookup m i n)

theorem typed_iff
    (get : ∀ i k, Implements sys (m.get i k) (fun h => ops.get h i k))
    (convert : ∀ v, Implements sys (m.convert v) (fun h => ops.convert h v))
    (size i arg) : Implements sys (typed m size i arg)
      (fun h => TypedArrays.Relative.readAt ops size h i arg) := by
  cases size with
  | none => exact Implements.done _
  | some n => exact chain (convert arg) (lookup_iff (m:=m) (ops:=ops) get i n)

def ordinary (m : IndexSearch.Methods S Q R) (r arg : Objects.Value) : Code S Q R Objects.Value :=
  next (IndexSearch.boxed m r) fun i =>
  next (m.get i Assign.lengthKey) fun raw =>
  next (m.convert raw) fun len =>
  next (m.convert arg) (lookup m i (ArraySearch.toLength len))

theorem ordinary_iff (ok : IndexSearch.Models sys m ops) (r arg) :
    Implements sys (ordinary m r arg) (fun h => ArrayRange.At.run ops h r arg) :=
  chain (IndexSearch.boxed_iff ok r) fun i =>
    chain (ok.get i Assign.lengthKey) fun raw =>
      chain (ok.convert raw) fun len =>
        chain (ok.convert arg) (lookup_iff (m:=m) (ops:=ops) ok.get i (ArraySearch.toLength len))

theorem ordinary_trace {e : Expansion (Heap S) Q R} (ok : IndexSearch.Models (plain e) m ops)
    {r arg h out t} :
    VM.Trace e (VM.start (ordinary m r arg) h) (VM.start (.done out) t) ↔
      ArrayRange.At.Reached ops h r arg (out,t) :=
  VM.execution_iff.trans ((ordinary_iff ok r arg).trans ArrayRange.At.run_iff)

end JsProof.Flow.RelativeAt
