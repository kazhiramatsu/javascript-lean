import Test262RuntimeLex
import Test262Source

/-!
ECMA-262 (2025) §§5.2.2, 12.3–12.4, 20.2.3.5. Keep token spellings and all intervening trivia, including CR and LF. No newline normalization. Every accepted ASCII body must be reconstructible from the token stream.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSourceText
open Values
open JsProof.Test262.Runtime (Lexeme Input)
open JsProof.Test262.Runtime.Lex (Part)

/-- The only extra IdentifierNames are disjoint from ordinary words.
The escaped spellings are kept distinct so no other grammar production
can accidentally accept an escaped reserved word. -/
def readUnit (line : Bool) (c : Char) (cs : Input) : Option (Part × Input) :=
  match c, cs with
  | '#', 'f' :: tail => some (.symbol (.word "#f"),tail)
  | '\\', 'u' :: '0' :: '0' :: '6' :: d :: tail =>
    if d == '1' || d == '2' || d == '3' then
      some (.symbol (.word (String.ofList ['\\',d])),tail)
    else none
  | '\\', 'u' :: '{' :: '6' :: '2' :: '}' :: tail => some (.symbol (.word "\\2"),tail)
  | '\\', 'u' :: '{' :: '0' :: '0' :: '0' :: '6' :: '3' :: '}' :: tail =>
    some (.symbol (.word "\\3"),tail)
  | _, _ => Runtime.Lex.read false line c cs

structure Token where
  kind : Lexeme
  line : Bool
  leading : Text
  raw : Text
  deriving Lean.ToExpr, DecidableEq

abbrev Tokens := List Token

structure Stream where
  tokens : Tokens
  trailing : Text
  deriving Lean.ToExpr

def Token.render (t : Token) : Text := t.leading ++ t.raw

def Stream.render (s : Stream) : Text :=
  s.tokens.flatMap Token.render ++ s.trailing

def prepend (line : Bool) (raw : Text) (p : Part) (rest : Stream) : Stream :=
  match p with
  | .symbol k => ⟨⟨k,line,[],raw⟩ :: rest.tokens, rest.trailing⟩
  | .space _ =>
    match rest.tokens with
    | [] => ⟨[],raw ++ rest.trailing⟩
    | t :: later => ⟨{t with leading := raw ++ t.leading} :: later,rest.trailing⟩

def used (cs rest : Input) : Text :=
  (cs.take (cs.length - rest.length)).map Char.toNat

def scan : Nat → Bool → Input → Option Stream
  | 0, _, _ => none
  | _+1, _, [] => some ⟨[],[]⟩
  | fuel+1, line, c :: cs => do
    let (p,more) ← readUnit line c cs
    let rest ← scan fuel p.after more
    return prepend line (used (c :: cs) more) p rest

inductive Scanned : Bool → Input → Stream → Prop where
  | done : Scanned line [] ⟨[],[]⟩
  | next {p : Part} : readUnit line c cs = some (p,more) →
      Scanned p.after more rest →
      Scanned line (c :: cs) (prepend line (used (c :: cs) more) p rest)

theorem scan_sound {fuel line cs s} (h : scan fuel line cs = some s) : Scanned line cs s := by
  induction fuel generalizing line cs s with
  | zero => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      rw [scan] at h
      cases rd : readUnit line c cs with
      | none => rw [rd] at h; cases h
      | some pair =>
        obtain ⟨p,more⟩ := pair
        rw [rd] at h
        change (scan n p.after more).bind _ = _ at h
        cases r : scan n p.after more with
        | none => rw [r] at h; cases h
        | some tail => rw [r] at h; cases h; exact .next rd (ih r)

def lexAll (body : String) : JsProof.Result Stream :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some s =>
    if Negative.ascii cs && Text.equal s.render (cs.map Char.toNat) then .ok s
    else JsProof.reject "source-text" "outside reversible ASCII source"
  | none => JsProof.reject "source-text" "outside Script token grammar"

theorem lex_lossless {body : String} {s : Stream} (h : lexAll body = .ok s) :
    Negative.ascii (bytes body) = true ∧ Scanned false (bytes body) s ∧
      s.render = (bytes body).map Char.toNat := by
  unfold lexAll at h
  dsimp only at h
  cases eq : scan ((bytes body).length+1) false (bytes body) with
  | none => rw [eq] at h; cases h
  | some u =>
    rw [eq] at h
    dsimp only at h
    split at h
    · rename_i valid
      cases h
      rw [Bool.and_eq_true] at valid
      exact ⟨valid.1,scan_sound eq,of_decide_eq_true valid.2⟩
    · cases h

/-- The spelling of the matched production starts with its first
token, omitting leading trivia, and ends with its last raw token. -/
def capture : Tokens → Tokens → Option Text
  | [], _ => none
  | first :: rest, tail =>
    let body := rest.take (rest.length - tail.length)
    if rest = body ++ tail then some (first.raw ++ body.flatMap Token.render) else none

theorem captured {ts tail : Tokens} {source : Text} (h : capture ts tail = some source) :
    ∃ first inside, ts = first :: (inside ++ tail) ∧
      source = first.raw ++ inside.flatMap Token.render := by
  cases ts with
  | nil => cases h
  | cons t rest =>
    rw [capture] at h
    dsimp only at h
    split at h
    · rename_i cut
      cases h
      exact ⟨t,_,congrArg (List.cons t) cut,rfl⟩
    · cases h

theorem source_bounds {ts tail : Tokens} {body raw : Text} (h : capture ts tail = some body) :
    ∃ lead, (Stream.mk ts raw).render = lead ++ body ++ (Stream.mk tail raw).render := by
  obtain ⟨first,inside,eq,rfl⟩ := captured h
  rw [eq]
  exact ⟨first.leading, by simp [Stream.render,Token.render,List.append_assoc]⟩

end JsProof.Test262.AsyncSourceText
