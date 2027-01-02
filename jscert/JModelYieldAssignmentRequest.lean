import JModelYieldAssignmentResume

/-!
After resumption the heap records every write, including cleanup on abrupt completion. The caller always regains the same local bindings before it inspects the completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldAssignment
open Test262 Destructuring
open BindingComposition (Code Exact machine atomStep atomic value chain next unavailable)
open Yielding (Slot Saved Pause Body Suspended)

open Flow (Runs)

abbrev Result := Destructuring.Value

def restore (s : Suspended) (a : Code Result) : Code Result :=
  .read fun caller => .write {caller with locals := s.bindings}
    (a.bind fun result => .read fun t => .write {t with locals := caller.locals} (.done result))

theorem restored {s : Suspended} {a : Code Result} {caller u : Destructuring.State}
    {r : Except Error Result} :
    Runs machine (restore s a) caller r u ↔
      ∃ t, Runs machine a {caller with locals := s.bindings} r t ∧
        u = {t with locals := caller.locals} := by
  rw [restore,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,op,last⟩
    rw [Runs.read_iff,Runs.write_iff] at last
    cases last
    exact ⟨_,op,rfl⟩
  · rintro ⟨t,op,rfl⟩
    exact ⟨_,_,op,.read (.write .done)⟩

theorem restore_exact (s : Suspended) {p : Code Result} {a : Action Result}
    (ok : Exact machine p a) : Exact machine (restore s p) (Yielding.resumeBody s a) := by
  intro caller out u
  rw [restored]
  constructor
  · rintro ⟨_,ran,rfl⟩
    exact Yielding.caller_restored (ok.mp ran)
  · rw [Yielding.resumeBody]
    dsimp only
    cases hit : a.run {caller with locals := s.bindings} with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨result,t⟩ := pair
      intro last
      cases last
      exact ⟨_,ok.mpr hit,rfl⟩

def publish (dest : Option String) (v : Result) (done : Bool) : Code Unit :=
  next (atomStep (allocate
    (.object [(.name "value",.data v true),(.name "done",.data (.flag done) true)]))) fun result =>
      match dest with
      | none => .done (.ok ())
      | some x => next (atomStep (Write.resolve true x)) fun
        | .mutable _ => atomStep (writeGlobal x result)
        | _ => .blocked "result binding"

theorem publish_exact (dest : Option String) (v : Result) (done : Bool) :
    Exact machine (publish dest v done) (Yielding.publish dest v done) := by
  rw [publish,Yielding.publish]
  apply chain (atomic _)
  intro result
  cases dest with
  | none => apply value
  | some =>
    apply chain (atomic _)
    intro ref
    cases ref with
    | mutable => apply atomic
    | _ => apply unavailable

def getResult (d : Bool) (p : Yielding.Task) (s : Suspended) : Code Unit :=
  next (restore s (resume d p.body s p.request)) fun v => publish p.result v true

theorem getResult_exact (d : Bool) (p : Yielding.Task) (s : Suspended) :
    Exact machine (getResult d p s) (Yielding.getResult d p s) :=
  chain (restore_exact s (resume_exact _ _ _ _)) fun _ => publish_exact _ _ _

def second (d : Bool) (p : Yielding.Task) (s : Suspended) : Code Unit :=
  match p.expected with
  | none => getResult d p s
  | some e => BindingComposition.observe e (getResult d p s)

theorem second_exact (d : Bool) (p : Yielding.Task) (s : Suspended) :
    Exact machine (second d p s) (Yielding.secondRequest d p s) := by
  rw [second,Yielding.secondRequest]
  cases p.expected with
  | none => exact getResult_exact _ _ _
  | some e => exact BindingComposition.observation e (getResult_exact _ _ _)

end JsProof.JSCert.Registered.YieldAssignment
