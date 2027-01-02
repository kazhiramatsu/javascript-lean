import JFlowActionArguments

/-!
Resolve the callee before evaluating the arguments. Its contract is
required only after the final argument succeeds. Return to the caller
with the exact local writes that took place while preparing the call.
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

open CallArguments
variable {es : List Flow.Expr} {name : String} {i : Nat} {fn : Flow.Decl}

def call (free : name ∉ keys) (found : Module.resolve m name = some i)
    (whereAt : Module.functionAt m i = some fn) (proc : Procedure m fn)
    (args : Arguments m keys rights es) (enough : fn.params.length ≤ es.length) :
    Numeric m keys rights (.call (.ident name) es) where
  compute input := (args.code.compute input).thenValue fun xs =>
    proc.code.compute (Frames.assign fn.params xs)
  valid := args.code.valid
  needs cs h f := args.code.needs cs h f ∧
    after (args.code.compute f).result (Allowed proc cs h i)
  covered := by
    intro cs ok h f
    refine ⟨args.code.covered ok h f,after_iff.mpr ?_⟩
    intro xs hit
    exact proc.permitted ok whereAt h xs ((args.size f xs hit).symm ▸ enough)
  runs := by
    intro cs s f gate scope
    have read := scope.base.parent name free i found
    have argv := args.code.runs gate.1 scope
    rw [Record.exit] at argv
    rw [Record.thenValue]
    cases hit : (args.code.compute f).result with
    | error err =>
      rw [hit] at argv
      exact Application.named_error read argv
    | ok xs =>
      rw [hit] at argv
      have size : fn.params.length ≤ xs.length := (args.size f xs hit).symm ▸ enough
      apply Application.named read argv
      have callee := proc.called (cs:=cs) whereAt
        (Journal.run s (args.code.compute f).log) xs size (by
          rw [Effects.heap];exact after_iff.mp gate.2 xs hit)
      change Runs _ _ _ ((Record.mk (proc.code.compute (Frames.assign fn.params xs)) []).exit big)
        (Journal.run s (args.code.compute f).log)
      cases h : proc.code.compute (Frames.assign fn.params xs) <;> rw [h] at callee <;> exact callee
  required := by
    intro cs s f out t scope ran
    have read := scope.base.parent name free i found
    have step := Application.named_prefix read ran
    obtain ⟨_,_,first⟩ := Application.prefix_run step
    have legal := args.code.required scope first
    refine ⟨legal,after_iff.mpr ?_⟩
    intro xs hit
    have size : fn.params.length ≤ xs.length := (args.size f xs hit).symm ▸ enough
    have argv := args.code.runs legal scope
    rw [Record.exit,hit] at argv
    have ok := proc.allowed whereAt size ((Application.next_iff argv).mp step)
    rw [Effects.heap] at ok
    exact ok

theorem enter_iff (free : name ∉ keys) (found : Module.resolve m name = some i)
    (whereAt : Module.functionAt m i = some fn) (proc : Procedure m fn)
    (args : Arguments m keys rights es) (enough : fn.params.length ≤ es.length)
    (scope : Scope m s keys f rights) :
    (∃ r t, Runs (guarded m cs) (eval m (.call (.ident name) es)) s r t) ↔
      args.code.needs cs s.heap f ∧ ∀ xs, (args.code.compute f).result = .ok xs →
        Allowed proc cs s.heap i xs := by
  rw [← after_iff]
  let code := call free found whereAt proc args enough
  constructor
  · rintro ⟨r,t,ran⟩
    exact code.required scope ran
  · intro ok
    exact ⟨_,_,code.runs ok scope⟩

end JsProof.JSCert.FlowBridge.Effects
