import FlowLocaleArray
import ObjectArrayLocale

/-! The array version obtains a receiver and measures it with Get,
in contrast to a typed witness. The locale separator and arguments
are already supplied by the caller when the scan begins. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.LocaleSchedule
open Objects (Heap)
open Values (Text)
open Objects.ArrayJoin (Visits)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {h t : Heap S} {acc sep : Text} {out : Objects.Completion Text}
  {p : Objects.ArrayJoin.Plan} {k work fuel : Nat}
open Objects.TypedArrays.Locale (Ops)
open Objects.ArrayLocale (Ran)
open ObjectEffect (Code chain next)
variable {m : Methods S Q R} {ops : Ops S} {v : Objects.Value} {args : List Objects.Value}

def prepare (m : Methods S Q R) (v : Objects.Value) (sep : Text) (args : List Objects.Value) :
    Code S Q R Objects.ArrayJoin.Plan :=
  next (IndexSearch.boxed m.base v) fun i =>
    Coercion.transform (JoinSchedule.measure (adapt m args) i)
      (Objects.Outcome.map fun n => ⟨i,n,sep⟩)

theorem prepare_iff (ok : Models sys m ops) (v sep args) :
    Implements sys (prepare m v sep args) fun h => Objects.ArrayLocale.prepare ops h v sep args :=
  chain (IndexSearch.boxed_iff ok.base v) fun i =>
    ObjectEffect.map (JoinSchedule.measure_iff (adapted ok args) i)
      (Objects.Outcome.map fun n => Objects.ArrayJoin.Plan.mk i n sep)

def ordinary (m : Methods S Q R) (v : Objects.Value) (sep : Text) (args : List Objects.Value) :
    Counted S Q R :=
  (prepare m v sep args).bind (finish (adapt m args))

theorem ordinary_iff (ok : Models sys m ops) :
    Runs sys (ordinary m v sep args) h (out,work) t ↔ Ran ops h v sep args (out,t) work := by
  rw [ordinary,Runs.bind_iff]
  constructor
  · rintro ⟨r,u,first,tail⟩
    have got := (prepare_iff ok _ _ _).mp first
    cases r with
    | typeError => cases tail; exact .typeError got
    | throwValue => cases tail; exact .thrown got
    | normal p => exact .ready got (observed (adapted ok args) tail)
  · intro hit
    cases hit with
    | typeError first | thrown first =>
      exact ⟨_,_,(prepare_iff ok _ _ _).mpr first,.done⟩
    | ready first seen =>
      exact ⟨_,_,(prepare_iff ok _ _ _).mpr first,realize (adapted ok args) seen seen.bound⟩

theorem ordinary_trace {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops) :
    VM.Trace e (VM.start (ordinary m v sep args) h) (VM.start (.done (out,work)) t) ↔
      Ran ops h v sep args (out,t) work := VM.execution_iff.trans (ordinary_iff ok)

end JsProof.Flow.LocaleSchedule
