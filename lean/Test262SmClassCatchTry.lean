import Test262SmClassCatchRead

/-!
The missing identifier is read before application arguments. This holds for an arbitrary continuation, including one that would read eval or compile strings. A return completion bypasses the catch, and the nested return bypasses the inner catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassCatch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World Action Handler)


open Objects.Compound.Env (Context Resolves resolve resolve_iff read)
open SmIntrinsicError (Kind)
open HarnessSelf (initial)

def absent : Context TryCatch.State :=
  {TryCatch.context true "p1" with referenceError := fun h =>
    (.object h.nodes.length,next .reference h)}

theorem unresolved :
    Resolves absent initial TryCatch.scopes (.normal none,initial) :=
  resolve_iff.mp rfl

-- GetValue on the callee precedes evaluation of the argument list.
-- The continuation includes evaluating the identifier eval itself.
def invoke (args : V → Action) : Action := fun h => do
  let (.normal ref,t) ← resolve absent h TryCatch.scopes | none
  let (c,u) ← read absent t ref
  match c with
  | .throwValue e => pure (.thrown e,u)
  | .normal (_,f) => args f u
  | .typeError => none

theorem skipped (args : V → Action) :
    invoke args initial = some (.thrown (.object initial.nodes.length),next .reference initial) :=
  rfl

def End.value : End → V
  | .bare => .undef
  | .null => .primitive .null

def leave (x : End) : Action := fun s => some (.returned x.value,s)

def protectedBody (args : V → Action) : First → Action
  | .missing => invoke args
  | .leave x => leave x

def nested (x : End) : Action :=
  TryFlow.run .undef (leave x)
    (some (TryCatch.catchAs "e" (fun s => some (.normal none,s)))) none

theorem bypass (x : End) (h : World) (k : Handler) :
    TryFlow.Execution .undef (leave x) (some k) none h (.returned x.value,h) :=
  TryFlow.run_iff.mp rfl

def rescue (r : Recovery) : Handler :=
  TryCatch.catchAs "e" (if r.nested then nested r.value else leave r.value)

theorem returned (r : Recovery) (v : V) (h : World) :
    rescue r v h = some (.returned r.value.value,h) := by
  obtain ⟨n,x⟩ := r
  cases n <;> rfl

def Program.exit (p : Program) : End :=
  match p.entry with
  | .leave x => x
  | .missing => p.rescue.value

def Program.afterTry (p : Program) : World :=
  match p.entry with
  | .leave _ => initial
  | .missing => next .reference initial

theorem body (p : Program) (args : V → Action) :
    TryFlow.Execution .undef (protectedBody args p.entry) (some (rescue p.rescue)) none
      initial (.returned p.exit.value,p.afterTry) := by
  obtain ⟨e,b,k⟩ := p
  cases e with
  | missing => exact TryFlow.caught (e:=.returned b.value.value) (skipped args) (returned b _ _)
  | leave x => exact bypass x _ _

theorem ready (p : Program) : Ready p.afterTry := by
  unfold Program.afterTry
  cases p.entry with
  | missing => exact SmIntrinsicError.initial.after _
  | leave => exact SmIntrinsicError.initial

theorem hidden_error {p : Program} (hit : p.entry = .missing) :
    p.afterTry.node initial.nodes.length = some SmIntrinsicError.Kind.reference.object ∧
    p.afterTry.nodes.length ≠ initial.nodes.length := by
  rw [Program.afterTry,hit]
  exact ⟨rfl,by decide⟩

end JsProof.Test262.SmClassCatch
