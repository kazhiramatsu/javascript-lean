import Test262SmClassPrototypeRead
import Test262SmClassLoopHarness

/-!
Read the two direct eval arguments as independent cooked strings, then inspect the class accessor heads and the following tokens. A syntax error is justified by a numeric token in the mandatory brace position. Unsupported code never counts as a rejected accessor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassAccessorSyntax
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded repack)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)

abbrev lex := SmClassPrototype.lex
abbrev piece := SmClassPrototype.piece
abbrev scheme := SmClassPrototype.scheme

inductive Kind where
  | getter | setter
  deriving Lean.ToExpr

structure Program where
  getter : Text
  setter : Text
  deriving Lean.ToExpr

def evaluation (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,.lp,.rp] t
  let (s,t) ← textToken (← take [.arrow,.word "eval",.lp] (← tight t))
  pure (s,← finish (← take [.rp,.rp] t))

def shell (t : Tokens) : Option Program := do
  let (a,t) ← evaluation t
  let (b,t) ← evaluation t
  guard t.isEmpty
  pure ⟨a,b⟩

def Kind.syntaxHead : Kind → List Lexeme
  | .getter => [.word "get",.word "a",.lp,.rp]
  | .setter => [.word "set",.word "a",.lp,.word "v",.rp]

def head (k : Kind) (t : Tokens) := do
  let t ← take [.word "class",.word "foo",.lc,.word "constructor",.lp,.rp,.lc,.rc] t
  take k.syntaxHead t

inductive Shape where
  | missing (n : Nat)
  | block

def recognize : Tokens → Option Shape
  | [⟨.number n,_⟩,⟨.rc,_⟩] => some (.missing n)
  | [⟨.lc,_⟩,⟨.rc,_⟩,⟨.rc,_⟩] => some .block
  | _ => none

def check (k : Kind) (s : Text) : Option Bool := do
  let t ← SmStrictSyntax.tokens s
  let rest ← head k t
  let shape ← recognize rest
  pure (match shape with | .missing _ => true | .block => false)

-- No semicolon insertion can supply the required opening brace.
def BodyBegins (t : Tokens) := ∃ tail, take [.lc] t = some tail

structure Rejected (k : Kind) (s : Text) : Prop where
  caseOf : ∃ t n a b, SmStrictSyntax.Spelled s t ∧ SmStrictSyntax.tokens s = some t ∧
    head k t = some [⟨.number n,a⟩,⟨.rc,b⟩] ∧ ¬ BodyBegins [⟨.number n,a⟩,⟨.rc,b⟩]

theorem missing {t n} (ok : recognize t = some (.missing n)) :
    ∃ a b, t = [⟨.number n,a⟩,⟨.rc,b⟩] := by
  unfold recognize at ok
  split at ok <;> cases ok
  exact ⟨_,_,rfl⟩

theorem check_iff {k s} : check k s = some true ↔ Rejected k s := by
  constructor
  · intro ok
    obtain ⟨t,lexed,ok⟩ := unpack ok
    obtain ⟨_,shape,ok⟩ := unpack ok
    obtain ⟨tag,hit,done⟩ := unpack ok
    cases tag with
    | block => cases done
    | missing n =>
      obtain ⟨a,b,rfl⟩ := missing hit
      refine ⟨⟨t,n,a,b,SmStrictSyntax.spelled lexed,lexed,shape,?_⟩⟩
      rintro ⟨_,eq⟩
      cases eq
  · rintro ⟨⟨_,_,_,_,_,scan,hit,_⟩⟩
    exact repack scan (repack hit rfl)

theorem block_continues {k s t a b c} (lexed : SmStrictSyntax.tokens s = some t)
    (body : head k t = some [⟨.lc,a⟩,⟨.rc,b⟩,⟨.rc,c⟩]) : check k s = some false :=
  repack lexed (repack body rfl)

def parse (t : Tokens) : Option Program := do
  let p ← shell t
  guard (check .getter p.getter).isSome
  guard (check .setter p.setter).isSome
  pure p

end JsProof.Test262.SmClassAccessorSyntax
