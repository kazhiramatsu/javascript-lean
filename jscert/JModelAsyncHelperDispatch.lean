import JModelAsyncHelperLoop

/-!
Each client reaction appends one label before dispatch. Transferring an adopted result settles its target before the capability returned by then.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Helper
open Test262 Flow.Linear FromSyncComposition
open AsyncFromHelpers (World Kind Log Site first adopt waiting succeed failure)

def forward (target dst : Nat) (out : Async.Outcome) : Command AsyncFromHelpers.Kind Log :=
  (settle target out).bind fun _ => settle dst succeed

theorem forward_eq (s : World) (target dst : Nat) (out : Async.Outcome) :
    store (forward target dst out) s = AsyncFromHelpers.forward s dst target out := by
  rw [forward,store_then,settle_eq,AsyncFromHelpers.forward]
  cases s.settle target out with
  | some => exact settle_eq _ _ _
  | none => rfl

def raise (p : AsyncFromHelpers.Program) (dst : Nat) (out : Async.Outcome) :
    Command AsyncFromHelpers.Kind Log :=
  match out with
  | .rejected _ => settle dst out
  | .fulfilled _ =>
    match p.scenario with
    | .resumed _ arg =>
      (request p.g ⟨.raise,arg⟩).bind fun req =>
        Flow.Linear.modify fun s => adopt s req dst .subject
    | _ => .blocked "missing suspended request"

theorem raise_eq (p : AsyncFromHelpers.Program) (s : World) (dst : Nat) (out : Async.Outcome) :
    store (raise p dst out) s = AsyncFromHelpers.raise p s dst out := by
  unfold raise AsyncFromHelpers.raise
  cases out with
  | rejected => exact settle_eq _ _ _
  | fulfilled =>
    cases p.scenario with
    | loop | direct => rfl
    | resumed _ arg =>
      dsimp only
      rw [store_bind,request_eq]
      cases s.request p.g ⟨.raise,arg⟩ <;> rfl

def report (dst : Nat) (out : Async.Outcome) : Command AsyncFromHelpers.Kind Log :=
  let note := match out with
    | .fulfilled _ => none
    | .rejected e => some e
  (Flow.Linear.modify fun s : World =>
    {s with extra := {s.extra with reports := s.extra.reports ++ [note]}}).bind
    fun _ => settle dst succeed

theorem report_eq (s : World) (dst : Nat) (out : Async.Outcome) :
    store (report dst out) s = AsyncFromHelpers.finish s dst out := by
  unfold report AsyncFromHelpers.finish
  dsimp only
  rw [store_then,modify_eq]
  exact settle_eq _ _ _

def react (p : AsyncFromHelpers.Program) : Handler AsyncFromHelpers.Kind Log :=
  fun src dst k out =>
    (Flow.Linear.modify fun s : World =>
      {s with extra := {s.extra with reactions := s.extra.reactions ++ [k.label]}}).bind fun _ =>
      match k with
      | .install site =>
        if out = succeed then attach src (.transfer site dst) else .blocked "installation failed"
      | .transfer _ target => forward target dst out
      | .firstAwait => raise p dst out
      | .check => identityProbe p dst out
      | .after => after p dst out
      | .terminal => endCheck src dst out
      | .next => next p src dst out
      | .close => close p src dst out
      | .report => report dst out

theorem handles (p : AsyncFromHelpers.Program) : Handles (react p) (AsyncFromHelpers.handle p) := by
  intro initial src dst k out
  unfold react AsyncFromHelpers.handle
  rw [store_then,modify_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  cases k with
  | install =>
    dsimp only
    by_cases h : out = succeed
    · rw [ite_eq_left h]
      unfold AsyncFromHelpers.installed
      dsimp only [guard]
      rw [ite_eq_left h]
      exact attach_eq _ _ _
    · rw [ite_eq_right h]
      unfold AsyncFromHelpers.installed
      dsimp only [guard]
      rw [ite_eq_right h]
      rfl
  | transfer => exact forward_eq _ _ _ _
  | firstAwait => exact raise_eq _ _ _ _
  | report => exact report_eq _ _ _
  | check => exact constructor_eq _ _ _ _
  | after => exact after_eq _ _ _ _
  | terminal => exact end_eq _ _ _ _
  | next => exact next_eq _ _ _ _ _
  | close => exact close_eq _ _ _ _ _

end JsProof.JSCert.Registered.Helper
