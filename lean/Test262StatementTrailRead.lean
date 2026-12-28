import Test262StatementTrailTail
import TestNegativeNames
import Test262AsyncFromSyncSyntax

/-!
Scan an entire IdentifierName. An escaped let reference must never be reinterpreted as the contextual declaration keyword. Require a line terminator before the next identifier. The empty-statement count has no source-length bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementTrail
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Runtime.Lex (Part)
open GeneratorMeta (unpack repack)

def marker := "@escaped-let"

def name (c : Char) (cs : List Char) : Option (Part × List Char) := do
  let (w,tail) ← Negative.Names.readName c cs
  if w.escaped then
    guard (w.text = "let")
    pure (.symbol (.word marker),tail.rest)
  else
    guard (w.text ≠ marker)
    pure (.symbol (.word w.text),tail.rest)

theorem escaped_only {c cs more} (ok : name c cs = some (.symbol (.word marker),more)) :
    ∃ w tail, Negative.Names.readName c cs = some (w,tail) ∧ w.escaped = true ∧
      w.text = "let" ∧ tail.rest = more := by
  obtain ⟨⟨w,tail⟩,read,ok⟩ := unpack ok
  dsimp only at ok
  split at ok
  · rename_i escaped
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    exact ⟨_,_,read,escaped,ScopeEval.allowed same,rfl⟩
  · obtain ⟨_,other,ok⟩ := unpack ok
    rw [guard] at other
    split at other
    · rename_i diff
      have pair := Prod.mk.inj (Option.some.inj ok)
      exact False.elim (diff (Lexeme.word.inj (Part.symbol.inj pair.1)))
    · cases other

def piece (line : Bool) (c : Char) (cs : List Char) :=
  if idStart c || c == '\\' then name c cs else Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,t) ← piece line c cs
    let rest ← scan n p.after t
    pure (p.emit line rest)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "statementTrail" "unsupported statement token"

inductive Mode where
  | both | sloppy
  deriving DecidableEq

inductive Program where
  | emptyList (count : Nat)
  | skipped
  | escapedName (n : Nat)
  deriving Lean.ToExpr

def count : Tokens → Option Nat
  | [] => some 0
  | ⟨.semi,_⟩::ts => (count ts).map Nat.succ
  | _ => none

theorem only_empty {ts n} (ok : count ts = some n) :
    ts.length = n ∧ ∀ t ∈ ts, t.lexeme = .semi := by
  induction ts generalizing n with
  | nil => cases ok; exact ⟨rfl,fun _ h => by cases h⟩
  | cons a ts ih =>
    obtain ⟨symbol,line⟩ := a
    cases symbol <;> try cases ok
    rw [count] at ok
    cases eq : count ts with
    | none => rw [eq] at ok;cases ok
    | some k =>
      rw [eq] at ok
      cases ok
      obtain ⟨len,semis⟩ := ih eq
      refine ⟨congrArg Nat.succ len,?_⟩
      intro t h
      cases h
      · rfl
      · exact semis _ ‹_›

def read : Mode → Tokens → Option Program
  | .both,[⟨.word "while",_⟩,⟨.lp,_⟩,⟨.word "false",_⟩,⟨.rp,_⟩,
           ⟨.word "debugger",_⟩,⟨.semi,_⟩] => some .skipped
  | .both,⟨.semi,_⟩::ts => do pure (.emptyList ((← count ts)+1))
  | .sloppy,[⟨.word "this",_⟩,⟨.dot,_⟩,⟨.word "let",_⟩,⟨.eq,_⟩,⟨.number n,_⟩,
             ⟨.semi,_⟩,⟨.word x,_⟩,⟨.word "a",true⟩,⟨.semi,_⟩,
             ⟨.word "var",_⟩,⟨.word "a",_⟩,⟨.semi,_⟩] =>
    if x = marker then some (.escapedName n) else none
  | _,_ => none

end JsProof.Test262.StatementTrail
