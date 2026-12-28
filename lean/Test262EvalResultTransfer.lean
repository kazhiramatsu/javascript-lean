import Test262AnnexConflictArgument
import Test262LexicalDynamicState

/-!
ECMA-262 edition 16 §19.2.1.1. Both eval paths share argument dispatch and completion transfer. The evaluator receives the actual direct flag and the effective strictness of the inner Script. Updated state survives both return and throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalResult
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)

structure Site where
  caller : Bool
  direct : Bool
  deriving Lean.ToExpr

def Site.strictCaller (site : Site) := site.direct && site.caller
def Site.strict (site : Site) (directive : Bool) := site.strictCaller || directive

theorem route (caller directive : Bool) :
    (Site.mk caller false).strictCaller = false ∧
    (Site.mk caller false).strict directive = directive ∧
    (Site.mk caller true).strict directive = (caller || directive) :=
  ⟨rfl,rfl,rfl⟩

/-- Parse failure means an established ECMAScript syntax error. No recognized
parse result at all is a distinct outcome and cannot make a test pass. -/
inductive Decoded (P : Type) where
  | syntaxError | empty
  | body (directive : Bool) (program : P)

inductive Completion where
  | empty
  | normal (v : V)
  | thrown (v : V)
  | syntaxError
  deriving DecidableEq

def transfer : Completion → Completion
  | .empty => .normal .undef
  | other => other

def asText : V → Option Text
  | .primitive (.text t) => some t
  | _ => none

structure Engine (P S : Type) where
  parse : Text → Option (Decoded P)
  eval : Bool → Bool → P → S → Option (Completion × S)

variable {P S : Type}

/-- HostEnsureCanCompileStrings is supplied by the caller. A disabled
string gate records an unsupported operation rather than guessing a host error. -/
def perform (e : Engine P S) (strings : Bool) (site : Site) (arg : V) (s : S) : Option (Completion × S) :=
  match asText arg with
  | none => some (.normal arg,s)
  | some input => do
    guard strings
    match ← e.parse input with
    | .syntaxError => pure (.syntaxError,s)
    | .empty => pure (.normal .undef,s)
    | .body directive body =>
      let (c,t) ← e.eval site.direct (site.strict directive) body s
      pure (transfer c,t)

inductive Performs (e : Engine P S) (strings : Bool) (site : Site) (arg : V) (s : S) :
    Completion → S → Prop
  | identity (v : asText arg = none) : Performs e strings site arg s (.normal arg) s
  | invalid (v : asText arg = some text) (openGate : strings = true)
      (syntaxChecked : e.parse text = some .syntaxError) :
      Performs e strings site arg s .syntaxError s
  | empty (v : asText arg = some text) (openGate : strings = true)
      (emptyBody : e.parse text = some .empty) :
      Performs e strings site arg s (.normal .undef) s
  | complete (v : asText arg = some text) (openGate : strings = true)
      (source : e.parse text = some (.body directive body))
      (execution : e.eval site.direct (site.strict directive) body s = some (c,t)) :
      Performs e strings site arg s (transfer c) t

theorem perform_iff {e : Engine P S} {strings site arg s c t} :
    perform e strings site arg s = some (c,t) ↔ Performs e strings site arg s c t := by
  constructor
  · intro ok
    unfold perform at ok
    cases h : asText arg with
    | none => rw [h] at ok; cases ok; exact .identity h
    | some text =>
      rw [h] at ok
      obtain ⟨_,op,ok⟩ := unpack ok
      have opens : strings = true := ScopeEval.allowed op
      obtain ⟨program,p,ok⟩ := unpack ok
      cases program with
      | syntaxError => cases ok; exact .invalid h opens p
      | empty => cases ok; exact .empty h opens p
      | body directive q =>
        obtain ⟨⟨value,after⟩,ran,ok⟩ := unpack ok
        cases ok
        exact .complete h opens p ran
  · intro ok
    cases ok with
    | identity h => rw [perform,h]
    | invalid h g p => rw [perform,h,g]; exact repack (show _ = some () from rfl) (repack p rfl)
    | empty h g p => rw [perform,h,g]; exact repack (show _ = some () from rfl) (repack p rfl)
    | complete h g p ran =>
      rw [perform,h,g]
      exact repack (show _ = some () from rfl) (repack p (repack ran rfl))

theorem disabled {e : Engine P S} (site arg s) (has : asText arg = some text) :
    perform e false site arg s = none := by rw [perform,has]; rfl

theorem retained {e : Engine P S} (site arg s strings) (skip : asText arg = none) :
    perform e strings site arg s = some (.normal arg,s) := perform_iff.mpr (.identity skip)

theorem parsesInvalid {e : Engine P S} (site s)
    (err : e.parse text = some .syntaxError) :
    perform e true site (.primitive (.text text)) s = some (.syntaxError,s) :=
  perform_iff.mpr (.invalid rfl rfl err)

theorem completed {e : Engine P S} {site text directive p s c t}
    (source : e.parse text = some (.body directive p))
    (ran : e.eval site.direct (site.strict directive) p s = some (c,t)) :
    perform e true site (.primitive (.text text)) s = some (transfer c,t) :=
  perform_iff.mpr (.complete rfl rfl source ran)

theorem deterministic {e : Engine P S} {strings site arg s c t d u}
    (first : Performs e strings site arg s c t) (second : Performs e strings site arg s d u) :
    c = d ∧ t = u := by
  have eq := Option.some.inj ((perform_iff.mpr first).symm.trans (perform_iff.mpr second))
  cases eq
  exact ⟨rfl,rfl⟩

end JsProof.Test262.EvalResult
