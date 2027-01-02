import JFlowExpressionStmt

/-!
A symbolic computation carries the result and the ordered local writes,
including effects preceding an abrupt completion. Its guards are necessary
and sufficient for the entire corresponding Flow action.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Effects
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula
open Frames Integers Bindings

variable {A B C D : Type} {m : Module} {s t : World} {keys : List String}
  {rights : Rights} {f : InputsByName} {cs : Contracts} {key : String}
  {a b c e : Flow.Expr} {p : Action B} {q : Action D}
  {emit : A → B} {send : C → D} {xs : Journal.Log} {op : Binary}

structure Record (A : Type) where
  result : Except BinaryScript.Fault A
  log : Journal.Log := []

def Record.exit (value : Record A) (emit : A → B) : Flow.Exit B :=
  match value.result with
  | .ok v => .ok (emit v)
  | .error e => .error (Comma.fault e)

theorem heap : (Journal.run s xs).heap = s.heap := by
  induction xs generalizing s with
  | nil => rfl
  | cons item rest ih => exact ih (s := changed s item.1 item.2)

theorem height : (Journal.run s xs).frames.length = s.frames.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons item rest ih => exact (ih (s := changed s item.1 item.2)).trans Bindings.depth

structure Checked (m : Module) (keys : List String) (rights : Rights)
    (emit : A → B) (p : Action B) where
  compute : InputsByName → Record A
  valid : ∀ input, Journal.Valid keys (compute input).log
  needs : Contracts → Heap → InputsByName → Prop
  covered : ∀ {cs}, Permitted m cs → ∀ h input, needs cs h input
  runs : ∀ {cs s input}, needs cs s.heap input → Scope m s keys input rights →
    Runs (guarded m cs) p s ((compute input).exit emit) (Journal.run s (compute input).log)
  required : ∀ {cs s input out t}, Scope m s keys input rights →
    Runs (guarded m cs) p s out t → needs cs s.heap input

theorem Checked.iff (code : Checked m keys rights emit p)
    (scope : Scope m s keys f rights) {out : Flow.Exit B} :
    Runs (guarded m cs) p s out t ↔ code.needs cs s.heap f ∧
      out = (code.compute f).exit emit ∧ t = Journal.run s (code.compute f).log := by
  constructor
  · intro proof
    have legal := code.required scope proof
    exact ⟨legal,proof.deterministic (code.runs legal scope)⟩
  · rintro ⟨legal,rfl,rfl⟩
    exact code.runs legal scope

def Checked.change {p' : Action B} (code : Checked m keys rights emit p)
    (eq : ∀ {cs s f out t}, Scope m s keys f rights →
      (Runs (guarded m cs) p' s out t ↔ Runs (guarded m cs) p s out t)) :
    Checked m keys rights emit p' where
  compute := code.compute
  valid := code.valid
  needs := code.needs
  covered := code.covered
  runs := fun gate scope => (eq scope).mpr (code.runs gate scope)
  required := fun scope run => code.required scope ((eq scope).mp run)

abbrev Numeric (m : Module) (keys : List String) (rights : Rights) (e : Flow.Expr) :=
  Checked m keys rights big (eval m e)

abbrev Predicate (m : Module) (keys : List String) (rights : Rights) (e : Flow.Expr) :=
  Checked m keys rights (id : Val → Val) (eval m e)

def lift (arg : Calculation m keys e) : Numeric m keys rights e where
  compute f := ⟨arg.compute f,[]⟩
  valid _ := .nil
  needs := arg.needs
  covered := arg.covered
  runs := by
    intro cs s f gate scope
    have run := arg.runs gate scope.base
    cases h : arg.compute f <;> rw [h] at run <;> exact run
  required := fun scope run => arg.required scope.base run

def test (arg : Condition.Test m keys e) : Predicate m keys rights e where
  compute f := ⟨arg.compute f,[]⟩
  valid _ := .nil
  needs := arg.needs
  covered := arg.covered
  runs := by
    intro cs s f gate scope
    have run := arg.runs gate scope.base
    cases h : arg.compute f <;> rw [h] at run <;> exact run
  required := fun scope run => arg.required scope.base run

end JsProof.JSCert.FlowBridge.Effects
