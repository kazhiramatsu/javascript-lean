import Test262EvalSyntaxEnter

/-!
An early failure bypasses assignment, loop updates, later iterations and sentinel statements. Both loop exits use TryLoop.Trace at the first true test. The fresh thrown object inherits from the realm's syntax error prototype and preserves all older heap entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSyntax
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take finish tight textToken numberToken)
open EvalResult (Site Engine Performs)
open JumpEval (realm allocateError)
open GeneratorMeta (World poisonCall)

abbrev Action := TryFlow.Action State V

def State.error (s : State) : Nat := (allocateError s.world).1
def State.raised (s : State) := {s with world := (allocateError s.world).2}

def attempt (caller : Bool) (p : Task) : Action := fun s => do
  let (.syntaxError,t) ← EvalResult.perform (engine State) true
    ⟨caller,p.direct⟩ (.primitive (.text p.text)) s | none
  pure (.thrown (.object t.error),t.raised)

def loop (k : Counter) (body : Action) : TryLoop.Loop State V :=
  ⟨k.test,body,k.advance⟩

def firstRound (k : Counter) (body : Action) : Action :=
  fun s => (loop k body).run 1 true .undef (k.write s 0)

/-- The continuation after an abrupt completion must be skipped.
In this fragment the normal continuations are outside the certified path. -/
def requireThrow (body : Action) : Action := fun s => do
  let (.thrown value,t) ← body s | none
  pure (.thrown value,t)

def pending (body : Action) : Action := fun s => do
  let (result,t) ← body s
  match result with
  | .normal (some v) => pure (result,t.set "value" v)
  | .thrown e => pure (.thrown e,t)
  | _ => none

def protect (site : Shell) (call : Action) : Action :=
  match site with
  | .guardIf | .named => requireThrow call
  | .target => requireThrow (pending call)
  | .helper => call
  | .nested => requireThrow (firstRound .outer (firstRound .inner call))
  | .localLoop => requireThrow (firstRound .localIndex (requireThrow call))

theorem propagate {body : Action} {s v t} (h : body s = some (.thrown v,t)) :
    requireThrow body s = some (.thrown v,t) :=
  repack h rfl

theorem assigned_only_on_success {body : Action} {s v t}
    (ok : body s = some (.normal (some v),t)) :
    pending body s = some (.normal (some v),t.set "value" v) :=
  repack ok rfl

theorem loop_skips {body : Action} {k s v t}
    (h : body (k.write s 0) = some (.thrown v,t)) :
    TryLoop.Trace (loop k body) 1 true .undef (k.write s 0) (.thrown v,t) :=
  .done (TryLoop.throw_skips (entered k s).1 h)

theorem leave {body : Action} {k s v t}
    (h : body (k.write s 0) = some (.thrown v,t)) :
    firstRound k body s = some (.thrown v,t) :=
  TryLoop.run_iff.mpr ⟨1,Nat.le_refl _,loop_skips h⟩

theorem protected_throw {body : Action} (site : Shell) {s v t}
    (hit : body (site.before s) = some (.thrown v,t)) :
    protect site body s = some (.thrown v,t) := by
  cases site with
  | guardIf | named => exact propagate hit
  | target => exact propagate (repack hit rfl)
  | helper => exact hit
  | nested => exact propagate (leave (leave hit))
  | localLoop => exact propagate (leave (propagate hit))

theorem raises {p : Task} {q} (bad : diagnose p.text = some q) (caller : Bool) (s : State) :
    attempt caller p s = some (.thrown (.object s.error),s.raised) :=
  repack ((perform_iff s ⟨caller,p.direct⟩ p.text).mpr ⟨q,bad⟩) rfl

theorem bypass {p : Task} {q} (bad : diagnose p.text = some q) (caller : Bool) (s : State) :
    protect p.site (attempt caller p) s =
      some (.thrown (.object (p.site.before s).error),(p.site.before s).raised) :=
  protected_throw p.site (raises bad caller _)

theorem no_store (s : State) :
    s.raised.global = s.global ∧
    s.world.heap.node s.error = none ∧
    s.raised.world.heap.node s.error = some JumpEval.instanceObject ∧
    GeneratorMeta.Chain s.raised.world.heap 1 s.error 12 true ∧
    ∀ i o, s.world.heap.node i = some o → s.raised.world.heap.node i = some o :=
  ⟨rfl,JumpEval.fresh s.world⟩

end JsProof.Test262.EvalSyntax
