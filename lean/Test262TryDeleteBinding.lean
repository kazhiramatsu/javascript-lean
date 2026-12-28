import Test262TryCatchDeclaration
import ObjectDeleteOperator

/-!
Resolve the identifier once without a GetValue. The non-strict delete operator delegates to the environment record. The lifetime of the catch binding is controlled by leaving the handler, independently of the unsuccessful deletion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryDelete
open TryCatch (State World V Frame Action context scopes enter)
open JsProof.Objects.Compound
open JsProof.Objects.Deletion (Hooks Operand Evaluation run_iff)
open GeneratorMeta (ascii unpack repack)

def binding (x : String) : Evaluation State Env.Record := fun h =>
  let c := context false x
  chain (Env.resolve c h scopes) fun owner t =>
    match owner with
    | none => some (.normal (.unresolvable c.name),t)
    | some r => some (.normal (.binding r c.name),t)

/-- Catch bindings and lexical cells in this projection are created with
    the deletable flag false. The global object uses ordinary [[Delete]]. -/
def hooks : Hooks State Env.Record where
  property := ⟨⟨0,fun _ => none,fun s _ _ => s⟩, TryCatch.calls,fun _ _ => none⟩
  referenceError := fun s => (.object 5,s)
  deleteBinding s owner k := match owner with
    | .frame _ => some (.normal false,s)
    | .object i _ => Objects.Deletion.remove s i (.string k)

def erase (x : String) (s : World) := Objects.Deletion.run hooks false (binding x) s

theorem erase_iff {x s out} :
    erase x s = some out ↔ Objects.Deletion.Deletes hooks false (binding x) s out :=
  Objects.Deletion.run_iff

theorem bound (name : String) (v : V) (rest : Frame) (s : World) :
    let t := enter s ((name,v)::rest)
    binding name t = some (.normal (.binding (.frame 1) (ascii name)),t) := by
  let t := enter s ((name,v)::rest)
  have load : (context false name).load t 1 = some v := by
    change TryCatch.lookup name ((name,v)::rest) = some v
    rw [TryCatch.lookup,ite_eq_left rfl]
  have yes : Env.resolve (context false name) t scopes = some (.normal (some (.frame 1)),t) :=
    Env.resolve_iff.mpr (.found (by rw [Env.has,load];rfl))
  change binding name t = _
  unfold binding
  dsimp only
  rw [yes]
  rfl

theorem kept (x : String) (v : V) (rest : Frame) (h : World) :
    let t := enter h ((x,v)::rest)
    Objects.Deletion.Deletes hooks false (binding x) t (.normal false,t) ∧
    TryCatch.read false x t = some (.normal (some v),t) := by
  refine ⟨erase_iff.mp ?_,TryCatch.local_read false x v rest h⟩
  unfold erase Objects.Deletion.run
  rw [bound]
  rfl

theorem unresolved {x h t}
    (missing : Env.Resolves (context false x) h scopes (.normal none,t)) :
    erase x h = some (.normal true,t) ∧
      TryCatch.read false x h = some (.thrown (.object 5),t) := by
  refine ⟨?_,TryCatch.missing missing⟩
  unfold erase Objects.Deletion.run binding
  dsimp only
  rw [Env.resolve_iff.mpr missing]
  rfl

end JsProof.Test262.TryDelete
