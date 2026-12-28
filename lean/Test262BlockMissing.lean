import Test262BlockMissingArgument
import Test262Reflexivity

/-!
Prove the three observations for arbitrary admitted integer payloads. Equality of the first observed number is the only dynamic obligation after the exact parse. In particular, no evaluation or outcome assumption about the unreachable eval text is required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockMissing
open Values (Text)
open GeneratorMeta (V key ascii num flag unpack repack)
open BlockBindings (Cmd Exec run literal restore catcher initial)
open EvalStrictness (ctor proto errorObject)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

def lex := AsyncFromSync.lexAll

namespace Read

def script : Reader Program := fun ts => do
  let t ← take [.word "var",.word "caught",.eq,.word "false",.semi,.word "try",.lc,.lc,
    .word "let",.word "xx",.eq] ts
  let (bound,t) ← numberToken t
  let (raised,t) ← numberToken (← AsyncFromSync.start "throw" (← take [.semi] t))
  let t ← take [.semi,.rc,.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "caught",.eq,
    .word "true",.semi,.word "assert",.dot,.word "sameValue",.lp,.word "e",.comma] t
  let (expected,t) ← numberToken t
  let t ← take [.rp,.semi,.lp,.word "function",.lp,.rp,.lc,.word "try",.lc,.word "assert",
    .dot,.word "sameValue",.lp,.word "xx",.comma,.word "undefined",.rp,.semi,.word "eval",
    .lp,.str (ascii "xx"),.rp,.semi,.word "assert",.lp,.word "false",.rp,.semi,.rc] t
  let t ← take [.word "catch",.lp,.word "e2",.rp,.lc,.word "assert",.lp,.word "e2",
    .word "instanceof",.word "ReferenceError",.rp,.semi,.rc,.rc,.rp,.lp,.rp,.semi,.rc,
    .word "assert",.lp,.word "caught",.rp,.semi] t
  pure (⟨bound,raised,expected⟩,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

def finalState (strict : Bool) (p : Program) :=
  let (v,t) := errorAt (checked strict p)
  restore (enter strict) (restore t (catcher t "e2" v))

structure Trace (strict : Bool) (p : Program) : Prop where
  declaration : declare = some (pending false)
  body : Exec (protectedBlock p) (enter strict) (.thrown (num p.raised)) (escaped strict p)
  write : AnnexEval.overwrite (escaped strict p).env.realm.globals "caught" (flag true) =
    some (probe strict p).env.realm.globals
  checkedFirst : (probe strict p).compare "e" (num p.expected) = some (checked strict p)
  same : num p.raised = num p.expected
  aborted : ∀ tail, firstArgument (checked strict p).env strict "xx" tail =
    some (.thrown (errorAt (checked strict p)).1,(errorAt (checked strict p)).2.env)
  caughtError :
    let (v,t) := errorAt (checked strict p)
    (catcher t "e2" v).load "e2" = some v ∧ Instance t.env v
  complete : (finalState strict p).env.active = [] ∧
    AnnexEval.own (finalState strict p).env.realm.globals "caught" = some (flag true)

def check (p : Program) := decide (num p.raised = num p.expected)

theorem check_iff (strict : Bool) (p : Program) : check p = true ↔ Trace strict p := by
  constructor
  · intro ok
    have same : num p.raised = num p.expected := of_decide_eq_true ok
    have proof := missing strict p
    exact ⟨flag_updates.1,(block_exit strict p).1,flag_updates.2.1,
      first_check same,same,missing_aborts proof.1,⟨rfl,proof.2.1⟩,rfl,flag_updates.2.2⟩
  · exact fun ok => decide_eq_true ok.same

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Trace caller p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff caller p).mpr ok⟩

theorem Pass.effects {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      ∀ mode, Trace mode p := by
  obtain ⟨ts,p,lexed,parsed,verified⟩ := replay ok
  exact ⟨ts,p,lexed,parse_iff.mp parsed,fun mode => (check_iff mode p).mp verified⟩

end JsProof.Test262.BlockMissing
