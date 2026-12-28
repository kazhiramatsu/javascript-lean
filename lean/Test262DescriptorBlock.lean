import Test262DescriptorBreak
import Test262DescriptorException

/-! Declaration instantiation includes the loop cursor and the var
bindings in catch blocks. The catch parameter itself is lexical. The
reader excludes references to it after the error-type guard. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorFlow
open DescriptorScripts (Statement Action Store Acts Sequence declared reserve)

inductive Block where
  | plain (s : Statement)
  | loop (q : Probe)
  | invoke (range strictDirective : Bool) (actions : List Action)
  | guarded (a : Action) (post : List Statement)
  | failIf (e : DescriptorScripts.Expr)
  deriving Lean.ToExpr, Repr

def setup (h : Store) : Block → Store
  | .plain s => declared h s
  | .loop q => reserve h q.cursor
  | .guarded _ post => post.foldl declared h
  | _ => h

def start (p : List Block) : Store := p.foldl setup DescriptorScripts.fresh

def step (strict helper : Bool) (h : Store) : Block → Option Store
  | .plain s => DescriptorScripts.step strict helper h s
  | .loop q => search h q
  | .invoke range directive actions => callback (strict || directive) range h actions
  | .guarded a post => handler strict helper h a post
  | .failIf e => DescriptorScripts.step strict helper h (.check (.negative e))

def Applies (strict helper : Bool) (h : Store) (b : Block) (t : Store) : Prop :=
  match b with
  | .plain s => Acts strict helper h s t
  | .loop q => Searches h q t
  | .invoke range directive actions => First (strict || directive) range h actions t
  | .guarded a post =>
    ∃ u, DescriptorScripts.perform strict h a = some (.typeError,u) ∧
      u.extra.invalid = false ∧ Sequence strict helper u post t
  | .failIf e => Acts strict helper h (.check (.negative e)) t

variable {strict helper : Bool} {h t : Store} {p : List Block}

theorem step_iff {b : Block} : step strict helper h b = some t ↔ Applies strict helper h b t := by
  cases b with
  | plain | failIf => exact DescriptorScripts.step_iff
  | loop => exact search_iff
  | invoke => exact callback_iff
  | guarded => exact handler_iff

inductive Executes (strict helper : Bool) : Store → List Block → Store → Prop where
  | empty : Executes strict helper base [] base
  | cons : Applies strict helper base b u → Executes strict helper u rest v →
      Executes strict helper base (b :: rest) v

def run (strict helper : Bool) (h : Store) : List Block → Option Store
  | [] => some h
  | b :: tail => do
    let u ← step strict helper h b
    run strict helper u tail

theorem run_iff : run strict helper h p = some t ↔ Executes strict helper h p t := by
  induction p generalizing h with
  | nil => exact ⟨fun eq => by cases eq;exact .empty,fun done => by cases done;rfl⟩
  | cons b rest ih =>
    rw [run,Option.bind_eq_bind,Objects.Assign.bind_some_iff]
    constructor
    · rintro ⟨u,first,more⟩
      exact .cons (step_iff.mp first) (ih.mp more)
    · intro ok
      cases ok with
      | cons first more => exact ⟨_,step_iff.mpr first,ih.mpr more⟩

theorem deterministic (a : Executes strict helper h p t)
    (b : Executes strict helper h p u) : t = u :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem continue_after_type_error {a : Action} {post : List Statement}
    (done : Executes strict helper h (.guarded a post :: p) t) :
    ∃ u v, DescriptorScripts.perform strict h a = some (.typeError,u) ∧
      Sequence strict helper u post v ∧ Executes strict helper v p t := by
  cases done with
  | cons head rest =>
    obtain ⟨u,throwing,_,caught⟩ := head
    exact ⟨u,_,throwing,caught,rest⟩

end JsProof.Test262.DescriptorFlow
