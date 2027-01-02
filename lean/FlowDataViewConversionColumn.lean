import FlowDataViewConversionStep
import FlowProfileAgreement

/-!
Run any stateful row plan in the dense forEach protocol. Each call gets its
index, value and receiver from the VM. A complete traversal fixes the result
of a second VM execution, including the entire external state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewConversionComposition
open Objects Objects.DataViews DataViewConversion Flow.Linear
open ByteConversions (Table Column atIndex)
open Values (Datum)
open DataViewFlow (Trace)
variable {p : DataViewConversion.Program} {s : Site} {t : Table} {xs : Column} {x y : Datum}
    {i : Nat} {mem next final : Bytes} {v : Objects.Value}


variable {S : Type} {f : Nat → Datum → Code S Unit} {before after other : S}

def effectOf (f : Nat → Datum → Code S Unit) : DenseForEach.Body S :=
  fun j value => store (f j value)

def Loop (f : Nat → Datum → Code S Unit) (values : Column) (before after : S) :=
  let ops := DenseForEach.ops (effectOf f)
  Flow.VM.Trace (Flow.Callback.Profile.machine ops).expand
    (Flow.VM.start (Flow.Callback.Profile.execute ops DenseForEach.request)
      ⟨DenseForEach.heap 0 values before true,[]⟩)
    (Flow.VM.start (.done (.ok .undef))
      ⟨DenseForEach.heap values.length [] after,(DenseForEach.events 0 values).reverse⟩)

theorem loop_iff : Loop f xs before after ↔
    ArrayCallback.Executes (DenseForEach.ops (effectOf f))
      (DenseForEach.heap 0 xs before true) DenseForEach.request
      ⟨.normal .undef,DenseForEach.heap xs.length [] after,DenseForEach.events 0 xs⟩ := by
  rw [Loop,Flow.VM.execution_iff]
  exact Flow.Callback.Profile.executes_iff
    (tr := ⟨.normal .undef,DenseForEach.heap xs.length [] after,DenseForEach.events 0 xs⟩)

theorem loop_unique (left : Loop f xs before after) (right : Loop f xs before other) :
    after = other :=
  congrArg (fun result => result.heap.extra.state)
    ((loop_iff.mp left).deterministic (loop_iff.mp right))

def visit (f : Nat → Datum → Code S Unit) : Nat → Column → Code S Unit
  | _,[] => .done ()
  | j,value::values => (f j value).bind fun _ => visit f (j+1) values

theorem head_iff : Trace (visit f i (x :: xs)) before () after ↔
    ∃ mid, Trace (f i x) before () mid ∧ Trace (visit f (i+1) xs) mid () after := by
  rw [visit,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,mid,first,last⟩
    exact ⟨mid,Flow.VM.execution_iff.mpr first,Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨mid,first,last⟩
    exact ⟨(),mid,Flow.VM.execution_iff.mp first,Flow.VM.execution_iff.mp last⟩

theorem visits_iff : Trace (visit f i xs) before () after ↔
    DenseForEach.Traversed (effectOf f) i xs before after := by
  induction xs generalizing i before with
  | nil =>
    constructor
    · intro run
      cases (trace_iff.mp run : some ((),before) = some ((),after))
      exact .nil
    · intro run; cases run; exact .refl
  | cons x xs ih =>
    rw [head_iff]
    constructor
    · rintro ⟨mid,head,tail⟩
      exact .cons (store_trace.mp head) (ih.mp tail)
    · intro run
      cases run with
      | cons head tail => exact ⟨_,store_trace.mpr head,ih.mpr tail⟩

theorem execute (hit : Trace (visit f 0 xs) before () after)
    (limit : xs.length ≤ ArraySearch.limit) : Loop f xs before after :=
  loop_iff.mpr ((visits_iff.mp hit).executed limit)

theorem append {ys : Column} :
    Trace (visit f i (xs ++ ys)) before () after ↔
    ∃ mid, Trace (visit f i xs) before () mid ∧ Trace (visit f (i+xs.length) ys) mid () after := by
  induction xs generalizing i before with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.add_zero]
    constructor
    · exact fun h => ⟨_,.refl,h⟩
    · rintro ⟨mid,zero,r⟩
      cases (trace_iff.mp zero : some ((),before) = some ((),mid))
      exact r
  | cons x xs ih =>
    rw [List.cons_append,head_iff,List.length_cons]
    have pos : i + (xs.length+1) = i + 1 + xs.length := (Nat.succ_add i xs.length).symm
    constructor
    · rintro ⟨m,h,last⟩
      obtain ⟨n,a,b⟩ := ih.mp last
      exact ⟨n,head_iff.mpr ⟨m,h,a⟩,pos.symm ▸ b⟩
    · rintro ⟨n,first,b⟩
      obtain ⟨m,h,a⟩ := head_iff.mp first
      exact ⟨m,h,ih.mpr ⟨n,a,pos ▸ b⟩⟩

end JsProof.Test262.DataViewConversionComposition
