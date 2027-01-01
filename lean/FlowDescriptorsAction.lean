import FlowDescriptorsExpr

/-!
A write captures its base and the value of its key before evaluating the
right-hand side. Conversion to a property key sees the resulting heap.
An abrupt child exits with its own heap and bypasses the final mutation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 5000
namespace JsProof.Test262.Descriptors
open Values Objects DescriptorScripts
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next lift normal require inspect prepare)

variable {sys : Runtime} {h t u : Store} {strict helper : Bool}
  {x : V} {result : Objects.Completion V} {e : DescriptorScripts.Expr} {a : DescriptorScripts.Action}

def withKey (x : V) (f : Key → Evaluator) : Computation :=
  .read fun h => match propertyKey h x with
    | some k => lift (f k)
    | none => .blocked "unsupported property key"

theorem withKey_matches (x : V) (f : Key → Evaluator) :
    Implements sys (withKey x f) (fun h => (propertyKey h x).bind fun k => f k h) := by
  intro s r u
  rw [withKey,Runs.read_iff]
  dsimp only
  cases propertyKey s x with
  | none => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | some k => exact Flow.ObjectEffect.atomic (f k)

def action (strict : Bool) : DescriptorScripts.Action → Computation
  | .evaluate e => expr e
  | .write base key rhs =>
    next (expr base) fun obj => next (expr key) fun x => next (expr rhs) fun value =>
      withKey x fun k h => assign strict h obj k value
  | .delete base key =>
    next (expr base) fun obj => next (expr key) fun x =>
      withKey x fun k h => erase strict h obj k

theorem action_matches (strict : Bool) (a : DescriptorScripts.Action) :
    Implements sys (action strict a) (fun h => perform strict h a) := by
  cases a with
  | evaluate e => exact expr_matches e
  | write base key rhs =>
    exact Flow.ObjectEffect.chain (expr_matches base) fun v =>
      Flow.ObjectEffect.chain (expr_matches key) fun k =>
      Flow.ObjectEffect.chain (expr_matches rhs) fun x =>
      withKey_matches k (fun p h => assign strict h v p x)
  | delete base key =>
    exact Flow.ObjectEffect.chain (expr_matches base) fun v =>
      Flow.ObjectEffect.chain (expr_matches key) fun k =>
      withKey_matches k (fun p h => erase strict h v p)

theorem action_iff :
    Runs sys (action strict a) h result t ↔ perform strict h a = some (result,t) :=
  action_matches strict a

theorem action_trace :
    Flow.VM.Trace expansion (Flow.VM.start (action strict a) h) (Flow.VM.start (.done result) t) ↔
    perform strict h a = some (result,t) :=
  Flow.VM.execution_iff.trans action_iff

theorem missing {c : Objects.Completion V} (absent : perform strict h a = none) :
    ¬ Runs sys (action strict a) h c t := by
  rw [action_iff,absent]
  exact fun bad => by cases bad

variable {base key rhs : DescriptorScripts.Expr} {target name : V} {b c : Store}

theorem write_order :
    Runs sys (action strict (.write base key rhs)) h (.normal x) t ↔
    ∃ obj u k v value w property, Runs sys (expr base) h (.normal obj) u ∧
      Runs sys (expr key) u (.normal k) v ∧ Runs sys (expr rhs) v (.normal value) w ∧
      propertyKey w k = some property ∧ assign strict w obj property value = some (.normal x,t) := by
  rw [action_iff,DescriptorScripts.write_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr expr_iff.symm (and_congr expr_iff.symm (and_congr expr_iff.symm Iff.rfl))

theorem write_abrupt (left : Runs sys (expr base) h (.normal target) b)
    (index : Runs sys (expr key) b (.normal name) c)
    (right : Runs sys (expr rhs) c result t) (abrupt : ∀ v, result ≠ .normal v) :
    Runs sys (action strict (.write base key rhs)) h result t := by
  apply action_iff.mpr
  have first := expr_iff.mp left
  have second := expr_iff.mp index
  have third := expr_iff.mp right
  rw [perform,first]
  simp only [Option.bind_eq_bind,Option.bind_some,Outcome.bind,second,third]
  cases result with
  | normal v => exact False.elim (abrupt v rfl)
  | _ => rfl

end JsProof.Test262.Descriptors
