import Test262SmStrictBindingsCallee

/-!
A mutable lexical, a strict declaration with a var list, and a pair of function-name assignments. A strict outer mode cannot accept the final unguarded named call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictBindings
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open Objects.TopLevel (Env Goal Cell)
open Negative.Bindings (Parameter boundNames)


def approved (m : Bool) : Program → Bool
  | .lexical n => (mutable m base (key "let_declared") (num n)).isSome
  | .formals ps xs => checkedForm m ps xs
  | .callee p => (runSelf m p).isSome

def Runs (m : Bool) : Program → Prop
  | .lexical n => ∃ done, Local m base (key "let_declared") (num n) done
  | .formals ps xs => Declares m ps xs
  | .callee p => ∃ t, runSelf m p = some t ∧ SelfRun m p t

theorem approved_iff {m p} : approved m p = true ↔ Runs m p := by
  cases p with
  | lexical n =>
    obtain ⟨done,valid⟩ := allowed m (outer:=base) (k:=key "let_declared") (num n) rfl
    rw [approved]
    rw [valid.run]
    exact ⟨fun _ => ⟨done,valid⟩,fun _ => rfl⟩
  | formals => exact formal_iff
  | callee p =>
    rw [approved]
    constructor
    · intro ok
      cases step : runSelf m p with
      | none => rw [step] at ok;cases ok
      | some t => exact ⟨_,step,ranSelf step⟩
    · rintro ⟨t,step,_⟩
      rw [step]
      rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs strict p

theorem verified {strict} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved strict p = true) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (loose : approved false p = true) (tight : approved true p = true) :
    ∀ m, Pass m (script m raw) := by
  intro m
  cases m
  · exact verified bind comment tokens parsed loose
  · exact verified bind comment tokens parsed tight

-- FunctionDeclaration yields an empty slot. The let case ends instead in
-- an assignment expression, and the last assertion returns explicit undefined.
def Statement (m : Bool) : Program → Option V → Prop
  | .lexical n, some v => ∃ done, Local m base (key "let_declared") (num n) done ∧
       mutable m base (key "let_declared") (num n) = some (v,done)
  | .formals ps xs, none => Declares m ps xs
  | .callee p, some v => v = .undef ∧ ∃ t, runSelf m p = some t ∧ SelfRun m p t
  | _,_ => False

def scriptValue (m : Bool) (slot : Option V) :=
  slot.getD (if m then str "use strict" else .undef)

def expected (m : Bool) : Program → V
  | .lexical n => num n
  | .formals _ _ => if m then str "use strict" else .undef
  | .callee _ => .undef

theorem completion {m p} (ok : Runs m p) :
    ∃ slot, Statement m p slot ∧ scriptValue m slot = expected m p := by
  cases p with
  | lexical n =>
    obtain ⟨d,good⟩ := ok
    exact ⟨some (num n),⟨d,good,good.run⟩,rfl⟩
  | formals => exact ⟨none,ok,rfl⟩
  | callee => exact ⟨some .undef,⟨rfl,ok⟩,rfl⟩

theorem Pass.replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved strict p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmStrictBindings
