import JModelAssignArrayInputs

/-! A successful transfer assigns the original target identity to
result. A caught TypeError retains the partial shrink, while a caught
RangeError must be a marked freshly allocated object. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTransfer
open Objects (Heap Object ObjectId Descriptor Key)
open Objects.Assign (program lengthKey indexKey)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (Handler Handles)
open Test262.ArrayAssignments (V Realm isArray named methods)
variable {i : ObjectId} {h u t : Realm} {k : Key} {v : V}
open Test262.ArrayAssignments (Input Use bind step)
open Flow.Linear.Gate (allow)
variable {items : List Input} {use : Use}

def receive (use : Use) : TransferVM.Continuation Test262.ArrayAssignments.State :=
  fun result => .read fun h =>
    insist (!h.extra.invalid) <|
      match use,result with
      | .throws false,.typeError => .done ()
      | .throws true,.throwValue (.object id) => insist (h.extra.errors.contains id) (.done ())
      | .declare,.normal (.object id) =>
        insist (named h "result").isNone (.write (bind h "result" id) (.done ()))
      | .store,.normal (.object id) =>
        insist (named h "result").isSome (.write (bind h "result" id) (.done ()))
      | _,_ => .blocked "unexpected assignment result"

theorem followed (use) : TransferVM.Following (receive use) (fun tr => Use.consume tr use) := by
  rintro ⟨result,h,events⟩
  dsimp only [receive,effect,Use.consume]
  apply allow
  intro _
  cases use with
  | declare | store =>
    cases result with
    | normal v =>
      cases v with
      | object id => apply allow; intro _; rfl
      | _ => rfl
    | _ => rfl
  | throws ty =>
    cases ty with
    | false => cases result <;> rfl
    | true =>
      cases result with
      | throwValue v =>
        cases v with
        | object id => apply allow; intro _; rfl
        | _ => rfl
      | _ => rfl

def invoke (items : List Input) (use : Use) : Code Unit :=
  (prepare items).bind fun (i,sources) => TransferVM.deliver port (.object i) sources (receive use)

theorem invoke_effect (items use h) :
    effect (invoke items use) h = (step h (.invoke items use)).map receipt := by
  rw [invoke,sequence,step]
  cases prep : Test262.ArrayAssignments.prepare h items with
  | none =>
    cases e : effect (prepare items) h with
    | none => rfl
    | some p =>
      obtain ⟨⟨i,vs⟩,t⟩ := p
      rw [prepared.mp (runs_iff.mpr e)] at prep
      cases prep
  | some p =>
    obtain ⟨i,vs,t⟩ := p
    rw [runs_iff.mp (prepared.mpr prep)]
    exact TransferVM.deliver_effect handles (followed use)

def Invoked (h : Realm) (items : List Input) (use : Use) (t : Realm) :=
  ∃ i vs ready tr, Runs machine (prepare items) h (i,vs) ready ∧ isArray ready i = true ∧
    TransferVM.History port methods ready (.object i) vs tr ∧ use.consume tr = some t ∧
    ∀ v, tr.result = .normal v → v = .object i

theorem invocation : Runs machine (invoke items use) h () t ↔ Invoked h items use t := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨⟨i,vs⟩,ready,prep,finish⟩
    obtain ⟨tr,seen,used⟩ := (TransferVM.observed handles (followed use)).mp finish
    refine ⟨_,_,_,_,prep,(prepared_brand prep).2.2.2,seen,used,?_⟩
    obtain ⟨result,heap,events⟩ := tr
    intro v eq
    change result = .normal v at eq
    cases eq
    exact Objects.Assign.result_identity (Objects.Assign.assigns_iff.mpr
      ((TransferVM.history handles).mp seen))
  · rintro ⟨i,vs,ready,tr,prep,_,seen,used,_⟩
    exact ⟨_,_,prep,(TransferVM.observed handles (followed use)).mpr ⟨_,seen,used⟩⟩

end JsProof.JSCert.Registered.ArrayTransfer
