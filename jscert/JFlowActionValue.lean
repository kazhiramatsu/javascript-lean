import JFlowActionBind

/-!
Finish a calculation by a pure operation. Arithmetic restrictions on
the right operand are proved for the values which can actually occur.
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

def Record.thenValue (value : Record A) (transform : A → Except BinaryScript.Fault C) :
    Record C :=
  ⟨match value.result with
   | .ok x => transform x
   | .error err => .error err, value.log⟩

def Checked.thenValue (first : Checked m keys rights emit p) (k : B → Action D)
    (transform : A → Except BinaryScript.Fault C)
    (done : ∀ {sys : Machine} {s : World} (f : InputsByName) (x : A),
      (first.compute f).result = .ok x →
      Runs sys (k (emit x)) s ((Record.mk (transform x) []).exit send) s) :
    Checked m keys rights send (Act.bind p k) where
  compute f := (first.compute f).thenValue transform
  valid := first.valid
  needs := first.needs
  covered := first.covered
  runs := by
    intro cs s f gate frame
    have step := first.runs gate frame
    rw [Record.exit] at step
    rw [Record.thenValue]
    cases hit : (first.compute f).result with
    | error err =>
      rw [hit] at step
      exact Application.stop step
    | ok x =>
      rw [hit] at step
      exact step.thenDo (done f x hit)
  required := by
    intro cs s f out t frame run
    obtain ⟨_,_,step⟩ := Application.prefix_run run
    exact first.required frame step

def truthOf (arg : Numeric m keys rights e) : Predicate m keys rights e where
  compute f := (arg.compute f).thenValue fun i => .ok (big i)
  valid := arg.valid
  needs := arg.needs
  covered := arg.covered
  runs := by
    intro cs s f gate frame
    have run := arg.runs gate frame
    rw [Record.exit] at run
    rw [Record.thenValue]
    cases h : (arg.compute f).result <;> rw [h] at run <;> exact run
  required := arg.required

def localRead (bound : key ∈ keys) : Numeric m keys rights (.ident key) where
  compute f := ⟨.ok (f key),[]⟩
  valid _ := .nil
  needs _ _ _ := True
  covered := fun _ _ _ => trivial
  runs := fun _ frame => Runs.localValue (frame.base.read key bound)
  required := fun _ _ => trivial

theorem Checked.value_world (first : Checked m keys rights emit p)
    (k : B → Action D) (transform : A → Except BinaryScript.Fault C)
    (done : ∀ {sys : Machine} {u : World} (f : InputsByName) (x : A),
      (first.compute f).result = .ok x →
      Runs sys (k (emit x)) u ((Record.mk (transform x) []).exit send) u)
    (scope : Scope m s keys f rights) {out : Flow.Exit D}
    (actual : Runs (guarded m cs) (Act.bind p k) s out t) :
    t = Journal.run s (first.compute f).log :=
  (((first.thenValue k transform done).iff scope).mp actual).2.2

end JsProof.JSCert.FlowBridge.Effects
