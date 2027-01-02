import JModelModuleStep
import Test262ModuleClient

/-!
The helper observes the presence of the completion handler before any
callback effects. The declaration allocates its two functions in order.
An empty try admits arbitrary binding actions in its skipped handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleClientSteps
open Test262 Test262.ModuleClient Values
open Flow (Plan Runs System)
open GeneratorMeta (World key)
open AsyncFactory (base ctor initial)

variable {S W Q R : Type} {sys : System (S × W) Q R} {s t : S} {w z : W}

def invoke (hasDone : Bool) (callback : Option (S → Helper.Return × S)) :
    Plan (S × W) Q R Helper.Trace :=
  if !hasDone then .done .testError else
    match callback with
    | none => .done .misuse
    | some call => .read fun st =>
      let (result,next) := call st.1
      .write (next,st.2) (.done (match result with
        | .throws v => .reportSync v
        | .nonThenable => .typeError
        | .promise (.fulfilled v) => .reaction (.fulfilled v) []
        | .promise (.rejected e) => .reaction (.rejected e) [e]))

theorem invoke_iff {hasDone : Bool} {callback : Option (S → Helper.Return × S)}
    {out : Helper.Trace} :
    Runs sys (invoke hasDone callback) (s,w) out (t,z) ↔
      Helper.run hasDone callback s = (out,t) ∧ w = z := by
  cases hasDone
  · change Runs sys (.done .testError) (s,w) out (t,z) ↔ _
    rw [Runs.done_iff]
    simp only [Helper.bypass, Prod.mk.injEq, and_assoc]
  · cases callback with
    | none =>
      change Runs sys (.done .misuse) (s,w) out (t,z) ↔ (Helper.Trace.misuse,s) = (out,t) ∧ w = z
      simp only [Runs.done_iff,Prod.mk.injEq,and_assoc]
    | some call =>
      obtain ⟨result,next,h⟩ : ∃ result next, call s = (result,next) := ⟨_,_,rfl⟩
      cases result with
      | promise o =>
        cases o <;> simp only [invoke,Helper.run,Bool.not_true,Bool.false_eq_true,
          ↓reduceIte,Runs.read_iff,h,Runs.write_iff,Runs.done_iff,Id.run,pure,Prod.mk.injEq,and_assoc] <;> rfl
      | throws _ | nonThenable =>
        simp only [invoke,Helper.run,Bool.not_true,Bool.false_eq_true,
          ↓reduceIte,Runs.read_iff,h,Runs.write_iff,Runs.done_iff,Id.run,pure,Prod.mk.injEq,and_assoc] <;> rfl

def make (name : String) : Plan (World × W) Q R Objects.ObjectId :=
  .read fun st =>
    let (idx,after) := AsyncFactory.allocate st.1 base name 0
    .write (after,st.2) (.done idx)

def build (name : String) : Plan (World × W) Q R (Objects.ObjectId × Objects.ObjectId) :=
  (make name).bind fun named => (make "").bind fun lit => .done (named,lit)

variable {machine : System (World × W) Q R} {x : String}

theorem build_iff {a b : Objects.ObjectId} {h : World} :
    Runs machine (build x) (initial .plain,w) (a,b) (h,z) ↔
      a = (Decl.named x).1 ∧ b = (Decl.literal x).1 ∧ h = Decl.state x ∧ w = z := by
  constructor
  · intro run
    rw [build,Runs.bind_iff] at run
    obtain ⟨i,u,first,rest⟩ := run
    rw [make,Runs.read_iff,Runs.write_iff,Runs.done_iff] at first
    obtain ⟨rfl,rfl⟩ := first
    obtain ⟨j,v,second,done⟩ := Runs.bind_iff.mp rest
    rw [make,Runs.read_iff,Runs.write_iff,Runs.done_iff] at second
    obtain ⟨rfl,rfl⟩ := second
    cases done
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact Runs.bind_iff.mpr ⟨_,_,.read (.write .done),
      Runs.bind_iff.mpr ⟨_,_,.read (.write .done),.done⟩⟩

def Branded (machine : System (World × W) Q R) (w : W) (name : String) : Prop :=
  ∃ a b h, Runs machine (build name) (initial .plain,w) (a,b) (h,w) ∧
    a ≠ b ∧ (h.role a).callable = true ∧ (h.role a).constructible = false ∧
    (∀ call : Objects.Calls Unit, Objects.get call h.heap b (key "constructor") (.object b) 12 =
      some (.normal (.object ctor),h.heap)) ∧
    (∀ call : Objects.Calls Unit, Objects.get call h.heap ctor (key "prototype") (.object ctor) 12 =
      some (.normal (.object base),h.heap)) ∧
    GeneratorMeta.ancestor h.heap base a 12 = some true ∧
    h.instanceTest (.object a) ctor = some true

theorem branded_iff : Branded machine w x ↔ Decl.Brand x := by
  constructor
  · rintro ⟨a,b,h,run,fresh,callable,ordinary,constructorGet,prototypeGet,ancestry,inst⟩
    obtain ⟨rfl,rfl,rfl,_⟩ := build_iff.mp run
    exact ⟨fresh,callable,ordinary,fun c => Objects.get_iff.mpr (constructorGet c),
      fun c => Objects.get_iff.mpr (prototypeGet c),GeneratorMeta.ancestor_iff.mp ancestry,inst⟩
  · intro h
    exact ⟨_,_,_,build_iff.mpr ⟨rfl,rfl,rfl,rfl⟩,h.fresh,h.callable,h.ordinary,
      fun c => Objects.get_iff.mp (h.constructorGet c),
      fun c => Objects.get_iff.mp (h.prototypeGet c),GeneratorMeta.ancestor_iff.mpr h.ancestry,
      h.instanceOf⟩

def attempt (k : Clause → TryFlow.Handler S Datum) (c : Clause) : S → Option S :=
  fun s => do
    let (.normal (some .undef),t) ← TryFlow.run .undef TryFlow.empty (some (k c)) none s | none
    return t

def clauses (k : Clause → TryFlow.Handler S Datum) (cs : List Clause) :
    Plan (S × W) Q R Unit :=
  ModuleStep.walk (fun c => ModuleStep.changeState (attempt k c)) cs

theorem clauses_iff {k : Clause → TryFlow.Handler S Datum} {cs : List Clause} :
    Runs sys (clauses k cs) (s,w) () (t,z) ↔ execute k cs s = some t ∧ w = z := by
  have same : cs.foldlM (fun a c => attempt k c a) s = execute k cs s := by
    induction cs generalizing s with
    | nil => rfl
    | cons c cs ih =>
      rw [execute]
      exact ih
  rw [←same]
  exact ModuleStep.walk_iff (fun c => ModuleStep.step (f := attempt k c)) cs

end JsProof.JSCert.Registered.ModuleClientSteps
