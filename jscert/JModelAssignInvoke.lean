import JModelAssignPrepare

/-! Treat a handled exception as a normal continuation on its own
heap. The invalidity bit takes priority even over a matching class. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AssignVM
open Objects (Heap ObjectId Key Descriptor)
open Test262.Assignments (Locals Realm V)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence fetch insist)
open Flow.Linear.Commands (receipt exact_run)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
variable {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.Assignments (Assignment Use methods store step)
open TransferVM (History Following deliver observed)
variable {a : Assignment} {use : Use} {cmp : Bool}

def receive (use : Use) : TransferVM.Continuation Locals :=
  fun reply => .read fun h =>
    if h.extra.invalid then .blocked "invalid callback" else
    match use,reply with
    | .throws true,.typeError => .done ()
    | .throws false,.throwValue (.object id) => insist (h.extra.errors.contains id) (.done ())
    | .ignore,.normal _ => .done ()
    | .declare n,.normal v => insist (Realm.load h n).isNone (.write (store h n v) (.done ()))
    | .store n,.normal v => insist (Realm.load h n).isSome (.write (store h n v) (.done ()))
    | _,_ => .blocked "unexpected result"

theorem gated (test : Bool) (h t : Realm) :
    effect (insist test (.write t (.done ()))) h =
      (if test then some t else none).map receipt := by
  cases test <;> rfl

theorem matches_error (test : Bool) (h : Realm) :
    effect (insist test (.done ())) h =
      (if test then some h else none).map receipt := by
  cases test <;> rfl

theorem followed (use) : Following (receive use) (fun tr => Use.consume tr use) := by
  rintro ⟨result,h,events⟩
  dsimp only [receive,effect,Use.consume]
  cases h.extra.invalid with
  | true => rfl
  | false =>
    cases use with
    | declare n | store n =>
      cases result with
      | normal v =>
        apply gated
      | _ => rfl
    | ignore => cases result <;> rfl
    | throws type =>
      cases type with
      | true => cases result <;> rfl
      | false => cases result with
        | throwValue v =>
          cases v with
          | object i => exact matches_error (h.extra.errors.contains i) h
          | _ => rfl
        | _ => rfl

def invoke (a : Assignment) (use : Use) : Code Unit :=
  (prepare a).bind fun (target,sources) =>
    deliver ordinary target sources (receive use)

theorem invoke_effect (cmp a use h) : effect (invoke a use) h =
    (step cmp h (.invoke a use)).map receipt := by
  rw [invoke,sequence,prepared,step]
  cases Assignment.prepare h a with
  | none => rfl
  | some args =>
    obtain ⟨v,vs,t⟩ := args
    exact TransferVM.deliver_effect handles (followed use)

theorem invoked_iff :
    Runs machine (invoke a use) h () t ↔
      ∃ target sources ready out,
        Runs machine (prepare a) h (target,sources) ready ∧
        History ordinary methods ready target sources out ∧ use.consume out = some t := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨⟨target,sources⟩,ready,prep,finish⟩
    obtain ⟨out,seen,used⟩ := (observed handles (followed use)).mp finish
    exact ⟨_,_,_,_,prep,seen,used⟩
  · rintro ⟨target,sources,ready,out,prep,seen,used⟩
    exact ⟨_,_,prep,(observed handles (followed use)).mpr ⟨_,seen,used⟩⟩

end JsProof.JSCert.Registered.AssignVM
