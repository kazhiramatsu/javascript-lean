import Test262BlockBindingsRead
import Test262Reflexivity

/-!
Kernel replay requires a full parse, a nonempty claim and operational traces for both caller modes. Every source check and nested invocation must actually run. Abrupt control that skips a required comparison cannot pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockBindings
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open EvalLexical (Binding select)
open LexicalInit (install access)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

def tests : List Event → Nat
  | [] => 0
  | .compared .. :: rest => tests rest + 1
  | _ :: rest => tests rest

def calls : List Event → Nat
  | [] => 0
  | .entered .. :: rest => calls rest + 1
  | _ :: rest => calls rest

def response : Option Literal → Exit → Bool
  | none,.normal => true
  | some v,.returned value => decide (value = v.val)
  | _,_ => false

def initial (strict : Bool) : State := {strict}

def inspect (strict : Bool) (p : Program) : Bool :=
  match run (p.compile strict) (initial strict) with
  | some (c,t) =>
    response p.expected c && decide (tests t.log = p.code.probes) &&
      decide (calls t.log = p.code.closures)
  | none => false

structure Trace (strict : Bool) (p : Program) (c : Exit) (t : State) : Prop where
  body : Exec (p.compile strict) (initial strict) c t
  responseChecked : response p.expected c = true
  allTests : tests t.log = p.code.probes
  invoked : calls t.log = p.code.closures

def Effects (strict : Bool) (p : Program) := ∃ c t, Trace strict p c t

theorem inspect_iff {strict p} : inspect strict p = true ↔ Effects strict p := by
  constructor
  · intro ok
    rw [inspect] at ok
    cases h : run (p.compile strict) (initial strict) with
    | none => rw [h] at ok; cases ok
    | some out =>
      obtain ⟨c,t⟩ := out
      rw [h] at ok
      dsimp only at ok
      rw [Bool.and_eq_true,Bool.and_eq_true] at ok
      exact ⟨c,t,exec_sound h,ok.1.1,of_decide_eq_true ok.1.2,of_decide_eq_true ok.2⟩
  · rintro ⟨c,t,w⟩
    rw [inspect,w.body.run_eq]
    dsimp only
    rw [w.responseChecked,w.allTests,w.invoked]
    simp

theorem Trace.restored {strict p c t} (ok : Trace strict p c t) :
    t.env.active = [] ∧ t.strict = strict := ⟨ok.body.frame.scope,ok.body.frame.mode⟩

theorem Trace.returned {strict p c t v} (ok : Trace strict p c t) (ret : p.expected = some v) :
    c = .returned v.val := by
  have test := ok.responseChecked
  rw [ret] at test
  cases c <;> try cases test; done
  exact congrArg Exit.returned (of_decide_eq_true test)

def check (p : Program) := inspect false p && inspect true p

theorem check_iff {p} : check p = true ↔ ∀ strict, Effects strict p := by
  rw [check,Bool.and_eq_true,inspect_iff,inspect_iff]
  exact ⟨fun ⟨a,b⟩ strict => by cases strict; exact a; exact b,fun h => ⟨h false,h true⟩⟩

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ ∀ strict, Effects strict p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,check_iff.mpr ok⟩

theorem Pass.effects {caller src} (ok : Pass caller src) :
    ∃ ts p c t, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      0 < p.count ∧ Trace caller p c t ∧ t.env.active = [] ∧ t.strict = caller := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  obtain ⟨c,t,w⟩ := ok caller
  exact ⟨ts,p,c,t,tokens,(parse_iff.mp parsed).1,(parse_iff.mp parsed).2,w,w.restored⟩

end JsProof.Test262.BlockBindings
