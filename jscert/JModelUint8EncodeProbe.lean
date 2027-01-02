import JModelUint8EncodeBlocks

/-!
A successful view must witness the current heap after the option getters.
Only TypeError corresponds to an absent expected answer. A thrown user
value is rejected even when its preceding log happens to match.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8EncodeProbe
open Test262 Objects Objects.Uint8Text Test262.Uint8Encode
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Values (Text)
open Uint8EncodeBlocks (emit)
variable {h : Heap Uint8Encode.Memory} {v : Objects.Completion Uint8Guard.Ready}
  {answer : Option Text} {p : Uint8Encode.Probe}

def deliver : Objects.Completion Uint8Guard.Ready → Code (Heap Uint8Encode.Memory) (Option Text)
  | .typeError => .done none
  | .throwValue _ => .blocked "unexpected user exception"
  | .normal ⟨c,view⟩ => .read fun h =>
    if view = some (witness h.extra.data) then
      (emit (url c) c.omitPadding h.extra.data).bind fun text => .done (some text)
    else .blocked "stale witness"

theorem deliver_iff (bytes : Octets h.extra.data) :
    Ends (deliver v) h answer h ↔ Uint8Encode.Output h.extra.data v answer := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff]
  cases v with
  | typeError =>
    constructor
    · intro run; cases run; exact .failed
    · intro ok; cases ok; rfl
  | throwValue value =>
    exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | normal ready =>
    obtain ⟨c,view⟩ := ready
    rw [deliver,effect]
    by_cases present : view = some (witness h.extra.data)
    · subst view
      rw [ite_eq_left rfl,Flow.Linear.sequence,Uint8EncodeBlocks.emit_eq]
      constructor
      · intro run; cases run; exact .success ((Base64.encode_iff bytes).mp rfl)
      · intro ok
        cases ok with
        | success seen => rw [← (Base64.encode_iff bytes).mpr seen]; rfl
    · rw [ite_eq_right present]
      exact ⟨fun h => (by cases h),fun ok => by cases ok; exact False.elim (present rfl)⟩

def enter (p : Uint8Encode.Probe) :=
  Uint8Gate.prepare (realm p.options p.before.length) .toBase64 Uint8Guard.target
    .undef (argument p.options)

def initialState (p : Uint8Encode.Probe) := initial .toBase64 p.options p.before

def Trial (p : Uint8Encode.Probe) :=
  Uint8Store.Ready (.full p.before) ∧ Uint8Store.Ready (.full p.after) ∧
  ∃ v h, Ends (enter p) (initialState p) v h ∧
    h.extra = Uint8Encode.Memory.mk p.after p.log ∧ Ends (deliver v) h p.answer h

theorem trial_iff : Trial p ↔ Recorded p := by
  constructor
  · rintro ⟨before,after,v,h,run,same,output⟩
    have bytes : Octets h.extra.data := by rw [same]; exact valid_bytes after
    have encoded := (deliver_iff bytes).mp output
    rw [same] at encoded
    exact ⟨before,after,v,h,Uint8Gate.prepared.mp run,same,encoded⟩
  · rintro ⟨before,after,v,h,run,same,output⟩
    have bytes : Octets h.extra.data := by rw [same]; exact valid_bytes after
    refine ⟨before,after,v,h,Uint8Gate.prepared.mpr run,same,(deliver_iff bytes).mpr ?_⟩
    rw [same]
    exact output

end JsProof.JSCert.Registered.Uint8EncodeProbe
