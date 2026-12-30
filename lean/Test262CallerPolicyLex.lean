import Test262WhiteLex
import Test262AsyncFromSyncSyntax
import Test262FunctionAccessLookup

/-!
Recognize a Use Strict Directive only with an exact raw spelling. The placeholder tokens contain punctuation that ordinary identifier names cannot produce. Dynamic code has its own UTF-16 decoding and lexical proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens Input)
open JsProof.Values (Text)
open GeneratorMeta (ascii)

def directive := Lexeme.word "directive:use strict"
def either := Lexeme.word "operator:||"

def part (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) :=
  if WhiteLex.exactSpelling c cs then some (.symbol directive,cs.drop 11)
  else match c,cs with
    | '|','|'::'='::_ => none
    | '|','|'::more => some (.symbol either,more)
    | _,_ => WhiteLex.part line c cs

theorem raw (h : WhiteLex.exactSpelling c cs = true) :
    (c = '\'' ∨ c = '"') ∧ ∃ rest, cs = (bytes "use strict" ++ [c]) ++ rest :=
  WhiteLex.spelling_iff.mp h

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | f+1,line,c::cs => do
    let (p,t) ← part line c cs
    let ts ← scan f p.after t
    pure (p.emit line ts)

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Runtime.Lex.Part} : part line c cs = some (p,tail) →
      Scanned p.after tail ts → Scanned line (c::cs) (p.emit line ts)

theorem sound {fuel} (ok : scan fuel line cs = some ts) : Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases ok
  | succ f ih =>
    cases cs with
    | nil => cases ok;exact .done
    | cons c cs =>
      obtain ⟨⟨p,t⟩,first,rest⟩ := Objects.Assign.bind_some_iff.mp ok
      obtain ⟨us,more,last⟩ := Objects.Assign.bind_some_iff.mp rest
      cases last
      exact .next first (ih more)

theorem Scanned.unique (x : Scanned line cs ts) (y : Scanned line cs us) : ts = us := by
  induction x generalizing us with
  | done => cases y;rfl
  | next first _ ih =>
    cases y with
    | next second rest =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (first.symm.trans second))
      rw [ih rest]

def tokenize (b : Input) : Option Tokens := scan (b.length+1) false b
def lex (body : String) : JsProof.Result Tokens :=
  match tokenize (bytes body) with
  | some ts => .ok ts
  | none => JsProof.reject "caller" "unsupported caller Script token"

theorem scanned {body ts} (h : lex body = .ok ts) : Scanned false (bytes body) ts := by
  unfold lex at h
  cases ok : tokenize (bytes body) with
  | none => rw [ok] at h;cases h
  | some us => rw [ok] at h;cases h;exact sound ok

def decoded (v : Text) : Option Tokens :=
  if v.all WhiteLex.bmp then tokenize (v.flatMap LiteralSpace.utf8) else none

theorem nested {v ts} (ok : decoded v = some ts) :
    v.all WhiteLex.bmp = true ∧ Scanned false (v.flatMap LiteralSpace.utf8) ts := by
  unfold decoded at ok
  split at ok
  next yes => exact ⟨yes,sound ok⟩
  next => cases ok

end JsProof.Test262.CallerPolicy
