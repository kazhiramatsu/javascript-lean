import Test262RegExpLexicalMatchTypes

/-! Lexical references retain their ordinary Script semantics in
either strictness mode. A reference cannot read a future declaration. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLexicalMatch
open Objects
open TopLevel (Env)
open PrimitiveHome (key)
open RegExpTrack (initialized)

def localValue (e : Env) (name : String) := e.read (.script false) (key name)

def Local (strict : Bool) (e : Env) (name : String) (v : Objects.Value) :=
  e.read (.script strict) (key name) = some v

theorem read_mode (strict : Bool) (e : Env) (n : String) :
    localValue e n = e.read (.script strict) (key n) := by
  unfold localValue
  unfold Env.read
  cases TopLevel.find (key n) e.locals with
  | some => rfl
  | none =>
    cases e.target.own (key n) with
    | none => rfl
    | some d =>
      cases d with
      | data _ a b c => cases a <;> cases b <;> cases c <;> rfl
      | accessor => rfl

theorem local_iff : localValue e name = some v ↔ Local strict e name v := by rw [read_mode strict];rfl

def eval (e : Env) : Operand → Option Objects.Value
  | .constant d => some (.primitive d)
  | .variableRef n => localValue e n

inductive Evaluated (strict : Bool) (e : Env) : Operand → Objects.Value → Prop where
  | constant : Evaluated strict e (.constant d) (.primitive d)
  | bound : Local strict e n v → Evaluated strict e (.variableRef n) v

theorem evaluated (strict : Bool) (ok : eval e arg = some v) : Evaluated strict e arg v := by
  cases arg with
  | constant => cases ok;exact .constant
  | variableRef => exact .bound (local_iff.mp ok)

structure Initialized (strict : Bool) (e : Env) (name : String) (v : Objects.Value) (u : Env) :
    Prop where
  tdz : e.read (.script strict) (key name) = none
  write : e.initialize (key name) v = some u
  read : Local strict u name v
  unmodified : e.target = u.target

theorem stored {e : Env} (strict : Bool) (ok : e.initialize (key name) v = some u) :
    Initialized strict e name v u := by
  obtain ⟨same,tdz,ready⟩ := initialized strict ok
  exact ⟨tdz,ok,ready,same⟩

theorem unavailable (made : Initialized strict e n v u) :
    eval e (.variableRef n) = none := by rw [eval,read_mode strict];exact made.tdz

end JsProof.Test262.RegExpLexicalMatch
