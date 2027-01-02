import FlowEvalBuiltinDelete

/-!
Construction checks the constructible slot before any call to build.
The catch creates an instance with TypeError.prototype as its parent.
Private name lookup runs in an empty environment with a second control
where the name is in scope. Neither observation performs field access.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalBuiltinComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Objects (Calls ObjectId Key Heap)
open Values (Text)
open GeneratorMeta (V Store num key ascii)
open EvalBuiltin (evalId lengthKey prototypeKey lengthDescriptor builtin world initial saved scopeHeap
  shortened Profile success trial)
variable {h t u : Store} {call : Calls Unit} {i : ObjectId} {k : Key}
  {v : V} {strict : Bool} {profile : Profile} {p : EvalBuiltin.Program}

open EvalBuiltin (caught Resolution privateName localObject)
abbrev Build := Store → ObjectId → List V → ObjectId → Option (Objects.Outcome Unit ObjectId)

def construct (build : Build) : Code Store (Objects.Completion ObjectId) :=
  .read fun h =>
    if ((world h).role evalId).constructible then
      .action (fun s => build s evalId [] evalId) "constructor failed"
    else .done .typeError

theorem construct_eq (build) :
    effect (construct build) initial = EvalBuiltin.construct build := rfl

theorem rejected (build) : Trace (construct build) initial .typeError initial := by
  rw [Trace,trace_iff,construct_eq]; exact (EvalBuiltin.not_constructor build).2.2.1

def fresh (proto : ObjectId) : Code Store ObjectId := .read fun h =>
  let (id,t) := h.allocate {prototype := some proto}
  require (h.node id = none) (.write t (.done id))

theorem allocated (proto) :
    Trace (fresh proto) initial (initial.allocate {prototype := some proto}).1
      (initial.allocate {prototype := some proto}).2 := by
  rw [Trace,trace_iff]; rfl

def caughtError (build : Build) (expected : Bool) : Action :=
  (construct build).bind fun
  | .typeError => (fresh 4).bind fun id => .read fun t =>
    require ((world t).instanceTest (.object id) 3 = some expected) (.done ())
  | _ => .blocked "expected TypeError"

theorem catch_iff {expected} {build : Build} :
    Trace (caughtError build expected) initial () t ↔ expected = true ∧ t = caught.2 := by
  have actual := (EvalBuiltin.not_constructor build).2.2.2.2
  constructor
  · intro run
    obtain ⟨c,m,captured,after⟩ := bind_iff.mp run
    obtain ⟨rfl,rfl⟩ := unique (rejected build) captured
    obtain ⟨i,h,created,seen⟩ := bind_iff.mp after
    obtain ⟨rfl,rfl⟩ := unique (allocated 4) created
    rw [Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,require_iff,Flow.Runs.done_iff] at seen
    exact ⟨Option.some.inj (seen.1.symm.trans actual),seen.2.2.symm⟩
  · rintro ⟨rfl,rfl⟩
    refine bind_iff.mpr ⟨_,_,rejected _,bind_iff.mpr ⟨_,_,allocated _,?_⟩⟩
    rw [Trace,trace_iff]; rfl

def resolve (src : Text) (scope : List Text) : Code Store Resolution :=
  require (src = ascii "o.#f") <|
    if EvalBuiltin.present privateName scope then .done .continueWithAccess
    else .done .syntaxError

theorem resolve_eq (src scope h) :
    effect (resolve src scope) h = EvalBuiltin.privateEval src scope h := by
  rw [resolve,require,EvalBuiltin.privateEval]
  by_cases ok : src = ascii "o.#f"
  · rw [ite_eq_left ok,ite_eq_left ok]
    cases EvalBuiltin.present privateName scope <;> rfl
  · rw [ite_eq_right ok,ite_eq_right ok]; rfl

def privateEval (src : Text) : Action :=
  (fresh 0).bind fun id => .read fun h =>
    require (h.node id = some {prototype := some 0}) <|
      (resolve src []).bind fun
      | .syntaxError => (resolve src [privateName]).bind fun
        | .continueWithAccess => .done ()
        | _ => .blocked "bound name was rejected"
      | _ => .blocked "unbound private name"

theorem private_iff {src} :
    Trace (privateEval src) initial () t ↔ src = ascii "o.#f" ∧ t = localObject.2 := by
  constructor
  · intro run
    obtain ⟨id,h,created,after⟩ := bind_iff.mp run
    obtain ⟨rfl,rfl⟩ := unique (allocated 0) created
    rw [Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,require_iff] at after
    obtain ⟨_,_,checked,_⟩ := Flow.Runs.bind_iff.mp after.2
    have eq := (require_iff.mp checked).1
    cases eq
    have ran : Trace (privateEval (ascii "o.#f")) initial () localObject.2 := by
      rw [Trace,trace_iff]; rfl
    exact ⟨rfl,(unique run ran).2⟩
  · rintro ⟨rfl,rfl⟩; rw [Trace,trace_iff]; rfl

end JsProof.Test262.EvalBuiltinComposition
