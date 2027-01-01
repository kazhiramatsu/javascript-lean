import FlowTypedCallbackBody

/-! Examine completion, staged output and each source assertion in order.
No observation mutates the callback heap or the event log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackComposition
open TypedCallback
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Prepared)
open GeneratorMeta (V)
open Objects.ArrayCallback (Trail)
open Flow.Linear (Code effect sequence ask ask_eq fetch insist continue_eq)
open Flow.Linear.Query (eval)
open Flow.Callback.Typed (walk)
abbrev Action := Flow.Callback.Entry.Code Log Call
abbrev World := Flow.Callback.Profile.State Log
abbrev runner (mode : Bool) := Flow.Callback.Entry.machine (respond mode)

def inspect (p : TypedCallback.Program) (mode : Bool) (c : Call) (out : Trail Log) :
    List TypedCallback.Check → Action Unit
  | [] => .done ()
  | t::ts => .read fun _ =>
    if t.actual.run p c out = some (t.expected.run mode) then inspect p mode c out ts
    else .blocked "wrong callback observation"

def conclude (p : TypedCallback.Program) (mode : Bool) (c : Call) (out : Trail Log) :
    Action TypedCallback.Target :=
  if goodExit c.exit out.result then
    match destination p c out with
    | some dest => (inspect p mode c out c.assertions).bind fun _ => .done dest
    | none => .blocked "invalid output"
  else .blocked "unexpected callback completion"

variable {p : TypedCallback.Program} {mode : Bool} {c : Call} {h t : World}
  {out : Trail Log} {dest : TypedCallback.Target}

theorem inspect_iff {xs : List TypedCallback.Check} :
    Flow.Runs (runner mode) (inspect p mode c out xs) h () t ↔
      (∀ a ∈ xs, a.actual.run p c out = some (a.expected.run mode)) ∧ h = t := by
  induction xs with
  | nil =>
    constructor
    · intro r; cases r; exact ⟨fun _ no => (by cases no),rfl⟩
    · rintro ⟨_,rfl⟩; exact .done
  | cons a xs ih =>
    rw [inspect,Flow.Runs.read_iff]
    by_cases ok : a.actual.run p c out = some (a.expected.run mode)
    · rw [ite_eq_left ok,ih]
      constructor
      · rintro ⟨rest,rfl⟩
        refine ⟨fun b mem => ?_,rfl⟩
        rcases List.mem_cons.mp mem with rfl | seen
        · exact ok
        · exact rest _ seen
      · exact fun r => ⟨fun b mem => r.1 b (.tail _ mem),r.2⟩
    · rw [ite_eq_right ok]
      exact ⟨fun no => (by cases no),fun z => False.elim (ok (z.1 a (.head _)))⟩

theorem accepted {exit : TypedCallback.Exit} {status : Objects.Completion V}
    (m : matched exit status) : goodExit exit status = true := by
  cases exit with
  | normal => obtain ⟨x,rfl⟩ := m; exact decide_eq_true rfl
  | testError => cases m; exact decide_eq_true ⟨rfl,rfl⟩
  | typeError => cases m; exact decide_eq_true rfl

theorem conclude_iff : Flow.Runs (runner mode) (conclude p mode c out) h dest t ↔
    destination p c out = some dest ∧ matched c.exit out.result ∧
      Observations p mode c out ∧ h = t := by
  rw [conclude]
  cases good : goodExit c.exit out.result with
  | false =>
    exact ⟨fun no => (by cases no),fun z => by cases good.symm.trans (accepted z.2.1)⟩
  | true =>
    rw [ite_eq_left rfl]
    cases destination p c out with
    | none => exact ⟨fun no => (by cases no),fun z => by cases z.1⟩
    | some target =>
      rw [Flow.Runs.bind_iff]
      constructor
      · rintro ⟨⟨⟩,u,prefixRun,last⟩
        cases last
        exact ⟨rfl,matched_exit good,inspect_iff.mp prefixRun⟩
      · rintro ⟨eq,_,obs,rfl⟩
        cases eq
        exact ⟨(),_,inspect_iff.mpr ⟨obs,rfl⟩,.done⟩

end JsProof.Test262.TypedCallbackComposition
