import JSiteDataInitial

/-! Every value payload of a well-formed completion is an ES5 Value. -/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {s v r o : T} {x : Objects.Value}

theorem Normal.payload (h : Normal s v) (eq : asVal v = .val x) : Value s (.val x) := by
  cases h with
  | value value =>
    obtain ⟨u,atVal⟩ := value.raw
    rw [atVal] at value eq
    change T.val u = _ at eq
    exact eq ▸ value
  | empty => cases eq
  | reference ref => cases ref <;> cases eq

theorem Result.payload (h : Result s r) (eq : r.atN 1 = .val x) : Value s (.val x) := by
  cases h with
  | normal normal => exact normal.payload eq
  | raised v | returned v => exact (Normal.value v).payload eq
  | stopped v _ | continued v _ =>
    rcases v with rfl | value
    · cases eq
    · exact (Normal.value value).payload eq

theorem Outcome.payload (h : Outcome o) (eq : (o.atN 1).atN 1 = .val x) :
    Value (o.atN 0) (.val x) := by
  cases h with
  | diverged => cases eq
  | terminated _ result => exact result.payload eq

end JsProof.JSCert.Typed.Invariant
