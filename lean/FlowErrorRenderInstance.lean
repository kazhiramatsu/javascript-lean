import FlowErrorRenderRealm

/-!
Observe the name after a possible ordinary assignment, then locate and
call the inherited toString method. The claim is checked against the
two actual values. A deterministic run recovers the canonical answers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorRenderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey)
open ErrorRender (V Store text initial make Input Assertion noGetters)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {call : Calls} {op : Methods} {v : V}
  {i : ObjectId} {x : Input} {a : Assertion} {k : Key} {n : Nat}

open ErrorRender (Claim)

def setName (dispatch : Calls) (obj : ObjectId) : Option Text → Code Store Unit
  | some y => put dispatch obj nameKey (text y) 2
  | none => .done ()

theorem changed (dispatch : Calls) (input : Input) :
    Trace (setName dispatch 5 input.name) input.fresh () input.ready := by
  have assigned := ErrorRender.assigned input dispatch
  rw [ErrorRender.Changed] at assigned
  cases eq : input.name with
  | none =>
    rw [eq] at assigned
    exact done_iff.mpr ⟨rfl,assigned.1.symm⟩
  | some =>
    rw [eq] at assigned
    exact put_iff.mpr assigned.1

def showError (methods : Methods) (dispatch : Calls) (obj : ObjectId) (fuel : Nat) :
    Code Store V :=
  (read dispatch obj toStringKey fuel).bind fun fn =>
    require (fn = .object 2) (render methods dispatch obj)

theorem show_error {j : ObjectId}
    (method : Objects.Get call h j toStringKey (.object j) n (.normal (.object 2),h))
    (output : Objects.ErrorText.Invoked op call h (.object i) (.normal v,t)) :
    Trace ((read call j toStringKey n).bind fun fn =>
      require (fn = .object 2) (render op call i)) h v t := by
  refine bind_iff.mpr ⟨_,_,read_iff.mpr method,?_⟩
  rw [require,ite_eq_left rfl]
  exact render_iff.mpr output

def instanceCall (methods : Methods) (dispatch : Calls) (input : Input) : Code Store (V × V) :=
  (create dispatch true input.message).bind fun obj =>
    (setName dispatch obj input.name).bind fun _ =>
      .read fun w =>
      (read dispatch obj nameKey w.nodes.length).bind fun title =>
        (showError methods dispatch obj 2).bind fun value => .done (title,value)

theorem returned (methods : Methods) (dispatch : Calls) (bound : x.valid = true) :
    Trace (instanceCall methods dispatch x) initial (text x.title,text x.answer) x.ready := by
  obtain ⟨made,_,_,_,_,title,method,answer⟩ := ErrorRender.invoked bound methods dispatch
  refine bind_iff.mpr ⟨_,_,create_iff.mpr made,?_⟩
  refine then_iff.mpr ⟨_,changed _ _,?_⟩
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,← Flow.VM.execution_iff]
  exact bind_iff.mpr ⟨_,_,read_iff.mpr title,bind_iff.mpr
    ⟨_,_,show_error method answer,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

def matchesClaim (pair : V × V) : Claim → Prop
  | .same s => pair.2 = text s
  | .nameAndText name s => pair.1 = text name ∧ pair.2 = text s
  | .defined => pair.2 ≠ .undef

theorem matches_iff (input : Input) (claim : Claim) :
    matchesClaim (text input.title,text input.answer) claim ↔ claim.agrees input := by
  cases claim with
  | same =>
    constructor <;> intro eq <;> cases eq <;> rfl
  | nameAndText =>
    constructor <;> rintro ⟨eq,ok⟩ <;> cases eq <;> cases ok <;> exact ⟨rfl,rfl⟩
  | defined => exact Iff.rfl

def Instance (input : Input) (claim : Claim) : Prop :=
  input.valid = true ∧ ∀ methods dispatch, ∃ out after,
    Trace (instanceCall methods dispatch input) initial out after ∧ matchesClaim out claim

theorem instance_iff {claim : Claim} :
    Instance x claim ↔ x.valid = true ∧ claim.agrees x := by
  constructor
  · rintro ⟨valid,run⟩
    obtain ⟨_,_,actual,ok⟩ := run (ErrorRender.ops noGetters) noGetters
    obtain ⟨rfl,_⟩ := unique (returned _ _ valid) actual
    exact ⟨valid,(matches_iff x claim).mp ok⟩
  · rintro ⟨valid,good⟩
    exact ⟨valid,fun methods dispatch =>
      ⟨_,_,returned methods dispatch valid,(matches_iff x claim).mpr good⟩⟩

end JsProof.Test262.ErrorRenderComposition
