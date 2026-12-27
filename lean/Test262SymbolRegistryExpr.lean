import Test262SymbolRegistryCall

/-! Nested calls thread the registry in evaluation order. An assertion
that catches an exception continues with the effects of its argument. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolRegistryScript
open Symbols
open BigIntMethod (Origin)

inductive Expr where
  | literal (x : V)
  | localVar (name : String)
  | typeOf (x : Expr)
  | box (x : Expr)
  | description (x : Expr)
  | invoke (r : Origin) (method : Option Method) (x : Expr)
  deriving Repr, Lean.ToExpr

def resume (out : Output) (k : State → V → Option Output) : Option Output :=
  match out.1 with
  | .error e => some (.error e,out.2)
  | .ok x => k out.2 x

def eval (s : State) : Expr → Option Output
  | .literal x => some (.ok x,s)
  | .localVar name => do
    let (_,x) ← s.env.find? (fun entry => entry.1 == name)
    return (.ok x,s)
  | .typeOf x => do
    resume (← eval s x) fun t v =>
      some (.ok (.primitive (.text (Assignments.ascii v.typeOf))),t)
  | .box x => do
    resume (← eval s x) fun t v => match v with
      | .token a => some (.ok (.wrapped a),t)
      | _ => none
  | .description x => do resume (← eval s x) describe
  | .invoke r m x => do resume (← eval s x) fun t => invoke t r m

theorem abrupt_argument (abrupt : eval s x = some (.error e,t)) :
    eval s (.invoke r m x) = some (.error e,t) := by rw [eval,abrupt];rfl

inductive Statement where
  | bind (name : String) (x : Expr)
  | compare (x y : Expr) (equal : Bool)
  | catches (e : Fault) (x : Expr)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def State.bind (t : State) (name : String) (x : V) :=
  {t with env := (name,x) :: t.env}

def State.count (t : State) := {t with assertions := t.assertions + 1}

def step (s : State) : Statement → Option State
  | .bind name x => do
    let (.ok v,t) ← eval s x | none
    return t.bind name v
  | .compare x y equal => do
    let (.ok a,t) ← eval s x | none
    let (.ok b,u) ← eval t y | none
    let (result,v) ← compare u a b
    if result = equal then return v.count else none
  | .catches e x => do
    let (.error actual,t) ← eval s x | none
    if actual = e then return t.count else none

inductive Step (s : State) : Statement → State → Prop where
  | bind : eval s x = some (.ok a,t) → Step s (.bind name x) (t.bind name a)
  | compare : eval s x = some (.ok a,t) → eval t y = some (.ok b,u) →
      SymbolRegistryScript.compare u a b = some (result,v) → Step s (.compare x y result) v.count
  | catches : eval s x = some (.error e,t) → Step s (.catches e x) t.count

theorem step_iff : step s cmd = some t ↔ Step s cmd t := by
  constructor
  · intro ok
    cases cmd <;> rw [step] at ok
    · obtain ⟨⟨_ | _,_⟩,hit,after⟩ := Objects.Assign.bind_some_iff.mp ok
      · cases after
      · cases after;exact .bind hit
    · obtain ⟨⟨_ | _,_⟩,first,after⟩ := Objects.Assign.bind_some_iff.mp ok
      · cases after
      obtain ⟨⟨_ | _,_⟩,second,rest⟩ := Objects.Assign.bind_some_iff.mp after
      · cases rest
      obtain ⟨⟨result,_⟩,same,last⟩ := Objects.Assign.bind_some_iff.mp rest
      dsimp only at last
      split at last
      next yes => cases yes;cases last;exact .compare first second same
      next => cases last
    · obtain ⟨⟨_ | _,_⟩,hit,after⟩ := Objects.Assign.bind_some_iff.mp ok
      · dsimp only at after
        split at after
        next yes => cases yes;cases after;exact .catches hit
        next => cases after
      · cases after
  · intro evidence
    cases evidence with
    | bind hit => rw [step,hit];rfl
    | catches hit => simp only [step,hit,Bind.bind,Option.bind,ite_true] <;> rfl
    | compare first second same =>
      simp only [step,first,second,same,Bind.bind,Option.bind,ite_true] <;> rfl

def execute : Program → State → Option State
  | [],s => some s
  | cmd :: rest,s => (step s cmd).bind (execute rest)

inductive Run : Program → State → State → Prop where
  | nil : Run [] s s
  | cons : Step s cmd t → Run rest t u → Run (cmd :: rest) s u

theorem execute_iff : execute p s = some t ↔ Run p s t := by
  constructor
  · induction p generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons _ _ ih =>
      intro ok
      obtain ⟨u,first,rest⟩ := Objects.Assign.bind_some_iff.mp ok
      exact .cons (step_iff.mp first) (ih rest)
  · intro run
    induction run with
    | nil => rfl
    | cons first _ ih => rw [execute,step_iff.mpr first];exact ih

theorem Run.deterministic (left : Run p s t) (right : Run p s u) : t = u :=
  Option.some.inj ((execute_iff.mpr left).symm.trans (execute_iff.mpr right))

def check (p : Program) :=
  match execute p {} with
  | some s => decide (0 < s.assertions) && s.log.all Entry.valid
  | none => false

structure Verified (p : Program) : Prop where
  binding : ∀ r, ∀ call : Objects.Calls Unit,
    Objects.Get call world (PrimitiveHome.address r .global) (PrimitiveHome.key "Symbol")
      (.object (PrimitiveHome.address r .global)) 1
      (.normal (.object (PrimitiveHome.address r .symbol)),world)
  members : ∀ r (m : SymbolRealm.Member), m.Resolved r
  hooks : ∀ h, Objects.Conversion.Exotic.Converts (operations h) Constant.toPrimitive.id
    holder (some .string) (.object 0) (h.result,holder)
  execution : ∃ s, Run p {} s ∧ 0 < s.assertions ∧
    ∀ prior, Earlier prior → Interprets prior s.history ∧
      BigIntMethod.Visits (Entry.Agrees prior) s.log

theorem verified (ok : check p = true) : Verified p := by
  refine ⟨Symbols.binding,SymbolRealm.resolved,hook_result,?_⟩
  rw [check] at ok
  cases hit : execute p {} with
  | none => rw [hit] at ok;cases ok
  | some t =>
    rw [hit,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨t,execute_iff.mp hit,ok.1,fun _ prior => ⟨interprets prior _,replay_all prior ok.2⟩⟩

end JsProof.Test262.SymbolRegistryScript
