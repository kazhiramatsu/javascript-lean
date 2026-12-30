import Test262SmSuperEvalParse

/-!
A recognized inner script inherits the strict class method scope in direct eval. A nested ordinary function instead blocks super. The disabled host gate and an unsupported inner program cannot pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)

abbrev Body := Scope → Command → Expression Unit
def text (s : Text) : V := .primitive (.text s)
def site := SmSuperAccess.site true

def compile (env : List Environment) (s : Text) : Option (EvalResult.Decoded (Scope × Command)) := do
  let command ← decode s
  match seek (.eval :: env) with
  | none => pure .syntaxError
  | some owner => pure (.body false (owner,command))

def engine (env : List Environment) (body : Body) : EvalResult.Engine (Scope × Command) Store :=
  ⟨compile env,fun direct strict code h => do
    guard (direct && strict && code.1.strict)
    let (.normal v,t) ← body code.1 code.2 h | none
    pure (.normal v,t)⟩

def dynamic (owner : Scope) (body : Body) (source : Text) (h : Store) :=
  EvalResult.perform (engine [.method owner] body) true site (text source) h

structure Evaluated (owner : Scope) (body : Body) (s : Text) (cmd : Command)
    (h : Store) (x : V) (t : Store) : Prop where
  source : Parsed s cmd
  retained : FoundMethod owner [.eval,.method owner]
  strict : owner.strict = true
  bodyRuns : body owner cmd h = some (.normal x,t)
  steps : EvalResult.Performs (engine [.method owner] body) true site (text s) h (.normal x) t
  result : dynamic owner body s h = some (.normal x,t)
  blocked : EvalResult.perform (engine [.method owner] body) false site (text s) h = none
  hidden : EvalResult.Performs (engine [.ordinary,.method owner] body) true site (text s) h
    .syntaxError h

theorem evaluated {h t : Store} {x s cmd} {owner : Scope} {body : Body}
    (ok : Parsed s cmd) (strict : owner.strict = true) (run : body owner cmd h = some (.normal x,t)) :
    Evaluated owner body s cmd h x t := by
  have normal : EvalResult.Performs (engine [.method owner] body) true site (text s) h
      (.normal x) t := by
    refine .complete (text:=s) (body:=(owner,cmd)) (directive:=false) (c:=.normal x) rfl rfl ?_ ?_
    · change compile [.method owner] s = _
      rw [compile,decode_iff.mpr ok];rfl
    · change (do
        guard (true && true && owner.strict)
        let (.normal v,next) ← body owner cmd h | none
        pure (.normal v,next) : Option (EvalResult.Completion × Store)) = _
      rw [strict,run];rfl
  refine ⟨ok,.nestedEval .here,strict,run,normal,EvalResult.perform_iff.mpr normal,
    EvalResult.disabled _ _ _ (text:=s) rfl,.invalid (text:=s) rfl rfl ?_⟩
  change compile [.ordinary,.method owner] s = _
  rw [compile,decode_iff.mpr ok];rfl

theorem unsupported {s} (outside : decode s = none) (owner body h) :
    dynamic owner body s h = none := by
  have missing : compile [.method owner] s = none := by rw [compile,outside];rfl
  change EvalResult.perform (engine _ _) _ _ _ _ = _
  have parse : (engine [.method owner] body).parse s = none := missing
  have no : ∀ f : EvalResult.Decoded (Scope × Command) → Option (EvalResult.Completion × Store),
      ((engine [.method owner] body).parse s).bind f = none := by
    intro f
    rw [parse];rfl
  rw [EvalResult.perform]
  exact no _

end JsProof.Test262.SmSuperEval
