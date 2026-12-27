import Test262ModuleLocalRead
import ObjectAssignPlan

/-!
First initialize an independent module environment. Then execute the
body in source order. The execution judgment checks the actual values of
both assertion operands. It records ordinary lexical initialization
separately from mutation of a var which already has its undefined value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLocal
open Objects Objects.TopLevel

def reserve (env : Env) : Stmt → Option Env
  | .declare kind x _ => env.declare .module (key x) kind
  | _ => some env

def instantiate (env : Env) : Program → Option Env
  | [] => some env
  | s::ss => (reserve env s).bind fun next => instantiate next ss

inductive Instantiated : Env → Program → Env → Prop where
  | nil : Instantiated env [] env
  | cons : reserve env s = some next → Instantiated next ss last → Instantiated env (s::ss) last

theorem instantiates {env last ss} (ok : instantiate env ss = some last) :
    Instantiated env ss last := by
  induction ss generalizing env with
  | nil =>
    rw [instantiate] at ok
    cases ok
    exact .nil
  | cons s ss ih =>
    rw [instantiate] at ok
    obtain ⟨next,head,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons head (ih rest)

theorem reserve_target {env next s} (ok : reserve env s = some next) :
    next.target = env.target := by
  cases s with
  | declare => exact declare_target ok
  | _ => change some env = some next at ok; cases ok; rfl

theorem Instantiated.unchanged {env ss last} (steps : Instantiated env ss last) :
    last.target = env.target := by
  induction steps with
  | nil => rfl
  | cons ok _ ih => exact ih.trans (reserve_target ok)

def initializeOrAssign (env : Env) (x : String) (v : Objects.Value) :
    Objects.TopLevel.Kind → Option Env
  | .variable => env.assign .module (key x) v
  | _ => env.initialize (key x) v

def step (env : Env) : Stmt → Option Env
  | .declare .variable _ none => some env
  | .declare .mutable x none => env.initialize (key x) .undef
  | .declare .constant _ none => none
  | .declare k x (some rhs) =>
    (rhs.eval env).bind fun v => initializeOrAssign env x v k
  | .update x rhs => (rhs.eval env).bind fun v => env.assign .module (key x) v
  | .observe b left right =>
    (left.eval env).bind fun x => (right.eval env).bind fun y =>
      if agrees b x y then some env else none
  | .publish .. | .empty => some env

inductive Step : Env → Stmt → Env → Prop where
  | var : Step env (.declare .variable x none) env
  | letEmpty : env.initialize (key x) .undef = some next → Step env (.declare .mutable x none) next
  | start : expr.eval env = some v → initializeOrAssign env x v k = some next →
      Step env (.declare k x (some expr)) next
  | update : expr.eval env = some v → env.assign .module (key x) v = some next →
      Step env (.update x expr) next
  | check : left.eval env = some x → right.eval env = some y → Satisfied b x y →
      Step env (.observe b left right) env
  | publish : Step env (.publish x y) env
  | empty : Step env .empty env

theorem stepped {env s next} (ok : step env s = some next) : Step env s next := by
  cases s with
  | declare k x init =>
    cases init with
    | none =>
      cases k <;> rw [step] at ok
      · cases ok; exact .var
      · exact .letEmpty ok
      · contradiction
    | some rhs =>
      rw [step] at ok
      obtain ⟨v,hv,result⟩ := Assign.bind_some_iff.mp ok
      exact .start hv result
  | update x rhs =>
    rw [step] at ok
    obtain ⟨v,hv,result⟩ := Assign.bind_some_iff.mp ok
    exact .update hv result
  | observe b left right =>
    rw [step] at ok
    obtain ⟨x,hx,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨y,hy,result⟩ := Assign.bind_some_iff.mp more
    cases matchResult : agrees b x y <;> rw [matchResult] at result
    · contradiction
    · cases result
      exact .check hx hy (agreed matchResult)
  | publish => rw [step] at ok; cases ok; exact .publish
  | empty => rw [step] at ok; cases ok; exact .empty

theorem init_or_set_target {env x v k next}
    (ok : initializeOrAssign env x v k = some next) : next.target = env.target := by
  cases k
  · exact set_target ok
  · exact init_target ok
  · exact init_target ok

theorem Step.unchanged {env s next} (proof : Step env s next) : next.target = env.target := by
  cases proof with
  | letEmpty h => exact init_target h
  | start _ h => exact init_or_set_target h
  | update _ h => exact set_target h
  | _ => rfl

def execute (env : Env) : Program → Option Env
  | [] => some env
  | s::ss => (step env s).bind fun next => execute next ss

inductive Runs : Env → Program → Env → Prop where
  | nil : Runs env [] env
  | cons : Step env s next → Runs next ss last → Runs env (s::ss) last

theorem runs {env last ss} (ok : execute env ss = some last) : Runs env ss last := by
  induction ss generalizing env with
  | nil => rw [execute] at ok; cases ok; exact .nil
  | cons s ss ih =>
    rw [execute] at ok
    obtain ⟨next,head,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped head) (ih rest)

theorem Runs.unchanged {env last ss} (proof : Runs env ss last) :
    last.target = env.target := by
  induction proof with
  | nil => rfl
  | cons head _ ih => exact ih.trans head.unchanged

end JsProof.Test262.ModuleLocal
