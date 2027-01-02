import JModelAsyncMachine
import FlowWithEvalAssign
import Test262AsyncWithMask

/-!
A with record and a global object record can point at the same object.
Use the shared environment resolver for both reads and writes, keeping
the selected record for inspection. A direct read skips the mask.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Masked
open Test262 Flow.Linear Objects.Compound
open AsyncWithMask (Store scope chainFor heap)
open GeneratorMeta (V)
open WithEvalComposition (resolve resolve_eq access access_eq)

def read (inside : Bool) : Code Store (Env.Record × V) :=
  (resolve (scope "v") (chainFor inside 0)).bind fun
    | .normal ref => (access (scope "v") ref).bind fun
      | .normal pair => .done pair
      | _ => .blocked "abrupt read"
    | _ => .blocked "abrupt resolution"

def write (inside : Bool) (v : V) : Code Store Env.Record :=
  (resolve (scope "v") (chainFor inside 0)).bind fun
    | .normal (some ref) => (WithEvalComposition.put (scope "v") ref v).bind fun
      | .normal () => .done ref
      | _ => .blocked "abrupt write"
    | _ => .blocked "unresolved target"

theorem read_eq (inside : Bool) (h : Store) :
    effect (read inside) h =
      (AsyncWithMask.lookup inside h).map (fun r => ((r.1,r.2.1),r.2.2)) := by
  rw [read,sequence,resolve_eq,AsyncWithMask.lookup]
  rcases Env.resolve (scope "v") h (chainFor inside 0) with _ | ⟨out,t⟩
  · rfl
  cases out with
  | normal ref =>
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,access_eq]
    rcases Env.read (scope "v") t ref with _ | ⟨out,u⟩
    · rfl
    cases out <;> rfl
  | _ => rfl

theorem write_eq (inside : Bool) (v : V) (h : Store) :
    effect (write inside v) h = AsyncWithMask.put inside v h := by
  rw [write,sequence,resolve_eq,AsyncWithMask.put]
  rcases Env.resolve (scope "v") h (chainFor inside 0) with _ | ⟨out,t⟩
  · rfl
  cases out with
  | normal ref =>
    rcases ref with _ | r
    · rfl
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,WithEvalComposition.put_eq]
    rcases Env.write (scope "v") t r v with _ | ⟨out,u⟩
    · rfl
    cases out <;> rfl
  | _ => rfl

def direct : Code Store V :=
  (WithEnvironment.getBinding (scope "v") 0).bind fun
    | .normal v => .done v
    | _ => .blocked "abrupt direct read"

theorem direct_eq (b : Bool) (g : V) (x : Option V) (n : Nat) :
    effect direct (heap b g x n) = some (g,heap b g x n) := by
  rw [direct,sequence,WithEnvironment.getBinding_eq]
  rfl

theorem shadow (g x : V) (n : Nat) :
    AsyncMachine.Ends (read true) (heap true g (some x) n) (.frame 0,x)
      (heap true g (some x) n) ∧
    AsyncMachine.Ends (read true) (heap false g (some x) n) (.object 0 true,g)
      (heap false g (some x) n) := by
  constructor
  · apply trace_iff.mpr; rw [read_eq,AsyncWithMask.local_read]; rfl
  · apply trace_iff.mpr; rw [read_eq,AsyncWithMask.unblocked]; rfl

end JsProof.JSCert.Registered.Masked
