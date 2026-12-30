import Test262SmEvalSyntaxCaught
import Test262Identifier
import ObjectStringReplace

/-!
The raw identifier and its EscapeSequence spelling receive distinct tokens even if they denote the same binding. A colon cannot occur in these IdentifierNames. The keyword test uses the raw spelling. Replacement and subsequent string parsing are distinct steps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncEscape
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open Runtime.Lex (Part)

def word (s : String) (escaped : Bool) : Lexeme :=
  .word (if escaped then "escaped:" ++ s else s)

def token (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) := do
  if idStart c || c == '\\' then
    let (name,escaped,t) ← Identifier.read c cs
    pure (.symbol (word name escaped),t)
  else Runtime.Lex.read false line c cs

theorem tokenized {line c cs p rest} (seen : token line c cs = some (p,rest))
    (id : idStart c || c == '\\') :
    ∃ name escaped, Identifier.Spells c cs name escaped rest ∧ p = .symbol (word name escaped) := by
  rw [token,ite_eq_left id] at seen
  obtain ⟨⟨name,escaped,t⟩,read,seen⟩ := GeneratorMeta.unpack seen
  cases seen
  exact ⟨name,escaped,Identifier.read_iff.mp read,rfl⟩

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,t) ← token line c cs
    pure (part.emit line (←scan n part.after t))

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | more {part : Part} (lexeme : token line c cs = some (part,t))
      (tail : Scanned part.after t ts) : Scanned line (c::cs) (part.emit line ts)

theorem scanned {n line cs ts} (ok : scan n line cs = some ts) : Scanned line cs ts := by
  induction n generalizing line cs ts with
  | zero => cases ok
  | succ n ih =>
    cases cs with
    | nil => cases ok; exact .done
    | cons c cs =>
      rw [scan] at ok
      obtain ⟨⟨p,t⟩,seen,ok⟩ := GeneratorMeta.unpack ok
      obtain ⟨tail,rest,ok⟩ := GeneratorMeta.unpack ok
      cases ok
      exact .more seen (ih rest)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | none => reject "syntax" "unsupported async identifier"
  | some ts => .ok ts

theorem covered {body ts} (ok : lex body = .ok ts) : Scanned false (bytes body) ts := by
  unfold lex at ok
  dsimp only at ok
  cases h : scan ((bytes body).length+1) false (bytes body) with
  | none => rw [h] at ok;cases ok
  | some x => rw [h] at ok;cases ok;exact scanned h

def rescan (s : Text) : Option Tokens := do
  guard (s.all (fun n => n < 128))
  let cs := ScopeEval.Inner.code s
  guard (cs.map Char.toNat = s)
  scan (s.length+1) false cs

theorem recovered {s ts} (ok : rescan s = some ts) :
    s.all (fun n => n < 128) = true ∧ (ScopeEval.Inner.code s).map Char.toNat = s ∧
      Scanned false (ScopeEval.Inner.code s) ts := by
  obtain ⟨_,a,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,b,ok⟩ := GeneratorMeta.unpack ok
  exact ⟨ScopeEval.allowed a,ScopeEval.allowed b,scanned ok⟩

def keyword (k : String) (l : Lexeme) := decide (l = word k false)
def denotes (k : String) (l : Lexeme) := keyword k l || decide (l = word k true)

theorem contextual :
    keyword "async" (word "async" true) = false ∧
    denotes "async" (word "async" true) = true ∧
    denotes "await" (word "await" true) = true := ⟨rfl,rfl,rfl⟩

def mark := ascii "###"
def raw := ascii "async"
def escaped := ascii "\\u0061sync"

def replace (source replacement : Text) := Strings.Replacement.applyText .once source mark replacement

theorem replaced (s r) :
    Strings.Replacement.Replaced .once s mark r (replace s r) :=
  Strings.Replacement.apply_iff.mp rfl

end JsProof.Test262.SmAsyncEscape
