import Test262ComputedExpression
import FlowEffect

/-!
Key expressions run left-to-right. Operand lookup, arithmetic and a
possible assignment are distinct machine steps. A skipped conditional
or logical arm performs no read and cannot incur a missing-name block.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)
open Flow.Effect (Implements)

abbrev NamePlan := Plan Global Empty Unit
abbrev names : Flow.System Global Empty Unit := Flow.plain Empty.elim

def select {α β : Type} (x : Option α) (k : α → NamePlan β) : NamePlan β :=
  match x with
  | none => .blocked "missing key operand"
  | some a => k a

def operand (o : Operand) : NamePlan Prim :=
  .read fun g => select (o.eval g) .done

def inspect (o : Operand) (k : Prim → NamePlan Prim) : NamePlan Prim :=
  (operand o).bind k

def save (target : String) (v : Prim) : NamePlan Prim :=
  .write (.localVar target v) (.done v)

def expression : Expression → NamePlan Prim
  | .functionKey src => .done (Transient.function src).key
  | .iteratorKey name => .read fun
    | .generator x finish =>
      if name = x then .done (Transient.iterator finish).key else .blocked "wrong generator"
    | _ => .blocked "missing generator"
  | .atom x => operand x
  | .compute op x y => inspect x fun a =>
      inspect y fun b => select (calculate op a b) .done
  | .choose cond yes no => inspect cond fun v =>
      operand (if v.datum.truth then yes else no)
  | .select op x y => inspect x fun a =>
      if op.takeRight a then operand y else .done a
  | .write x y => inspect (.variable x) fun _ =>
      inspect y (save x)
  | .update op x y => inspect (.variable x) fun a =>
      inspect y fun b => select (calculate op a b) (save x)
  | .shortAssign op x y => inspect (.variable x) fun a =>
      if !op.takeRight a then .done a else inspect y (save x)

variable {g t : Global} {v : Prim} {o : Operand} {k : Prim → NamePlan Prim}

theorem operand_iff :
    Runs names (operand o) g v t ↔ o.eval g = some v ∧ g = t := by
  rw [operand,Runs.read_iff]
  cases o.eval g with
  | none => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
  | some a => rw [select,Runs.done_iff,Option.some.injEq]

theorem inspect_iff :
    Runs names (inspect o k) g v t ↔ Runs names (select (o.eval g) k) g v t := by
  rw [inspect,Runs.bind_iff]
  constructor
  · rintro ⟨a,u,ran,rest⟩
    obtain ⟨ok,rfl⟩ := operand_iff.mp ran
    rw [ok]; exact rest
  · intro ok
    cases eq : o.eval g with
    | none => rw [eq] at ok; cases ok
    | some a =>
      rw [eq] at ok
      exact ⟨a,g,operand_iff.mpr ⟨eq,rfl⟩,ok⟩

theorem expression_iff (e : Expression) :
    Implements names (expression e) (fun g => e.eval g) := by
  intro g v t
  dsimp only
  cases e with
  | functionKey => exact Implements.done _
  | iteratorKey name =>
    rw [expression,Runs.read_iff]
    cases g with
    | generator x finish =>
      by_cases eq : name = x
      · dsimp only [Expression.eval]; rw [ite_eq_left eq,ite_eq_left eq]; exact Implements.done _
      · dsimp only [Expression.eval]; rw [ite_eq_right eq,ite_eq_right eq]; exact Implements.blocked _
    | _ => exact Implements.blocked _
  | atom x =>
    rw [expression,Expression.eval,operand_iff]
    cases x.eval g with
    | none => exact ⟨fun ⟨bad,_⟩ => (by cases bad),fun bad => by cases bad⟩
    | some a => simp only [Option.some.injEq,Option.bind_eq_bind,Option.bind_some,
        Option.pure_def,Prod.mk.injEq]
  | compute op x y =>
    rw [expression,Expression.eval,inspect_iff]
    cases x.eval g with
    | none => exact Implements.blocked _
    | some a =>
      rw [select,inspect_iff]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases y.eval g with
      | none => exact Implements.blocked _
      | some b =>
        dsimp only [select,Option.bind_some]
        cases calculate op a b with
        | none => exact Implements.blocked _
        | some => exact Implements.done _
  | choose x yes no =>
    rw [expression,Expression.eval,inspect_iff]
    cases x.eval g with
    | none => exact Implements.blocked _
    | some a =>
      rw [select,operand_iff]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases (if a.datum.truth then yes else no).eval g with
      | none => exact ⟨fun ⟨bad,_⟩ => (by cases bad),fun bad => by cases bad⟩
      | some b => simp only [Option.some.injEq,Option.bind_some,Option.pure_def,Prod.mk.injEq]
  | select op x y =>
    rw [expression,Expression.eval,inspect_iff]
    cases x.eval g with
    | none => exact Implements.blocked _
    | some a =>
      dsimp only [select,Option.bind_eq_bind,Option.bind_some]
      split
      · rw [operand_iff]
        cases y.eval g with
        | none => exact ⟨fun ⟨bad,_⟩ => (by cases bad),fun bad => by cases bad⟩
        | some b => simp only [Option.some.injEq,Option.bind_some,Option.pure_def,Prod.mk.injEq]
      · exact Implements.done _
  | write x y =>
    rw [expression,Expression.eval,inspect_iff,Operand.eval]
    cases g.read x with
    | none => exact Implements.blocked _
    | some =>
      rw [select,inspect_iff]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases y.eval g with
      | none => exact Implements.blocked _
      | some b => rw [select,save,Runs.write_iff]; exact Implements.done _
  | update op x y =>
    rw [expression,Expression.eval,inspect_iff,Operand.eval]
    cases g.read x with
    | none => exact Implements.blocked _
    | some a =>
      rw [select,inspect_iff]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases y.eval g with
      | none => exact Implements.blocked _
      | some b =>
        dsimp only [select,Option.bind_some]
        cases calculate op a b with
        | none => exact Implements.blocked _
        | some c => dsimp only [select,save]; rw [Runs.write_iff]; exact Implements.done _
  | shortAssign op x y =>
    rw [expression,Expression.eval,inspect_iff,Operand.eval]
    cases g.read x with
    | none => exact Implements.blocked _
    | some a =>
      dsimp only [select,Option.bind_eq_bind,Option.bind_some]
      split
      · exact Implements.done _
      · rw [inspect_iff]
        cases y.eval g with
        | none => exact Implements.blocked _
        | some b => rw [select,save,Runs.write_iff]; exact Implements.done _

end JsProof.Test262.Classes.ComputedFlow
