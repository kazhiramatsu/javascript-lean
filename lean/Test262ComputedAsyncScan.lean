import Test262ComputedDecimalLex
import Test262Computed
import Test262AsyncSourceTextModel

/-!
ES2025 §§15.9 and 20.2.3.5. Capture the exact raw ASCII slice of an empty async arrow, including both no-LineTerminator checks. The shared functionKey token represents a transient callable used only for ToPropertyKey.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedAsync
open Values (Text)
open Classes.DecimalKeys (splitBind)
open Classes.WithComputed (Token Kind SourceFunction Program Expression Global Prim)
open Classes.WithComputed.FunctionSource (Part take expected take_source)

abbrev Input := List Char
abbrev Tokens := Classes.WithComputed.Tokens

def parts := (bytes "async").map Part.char ++ [.gap true] ++ expected .arrow

def capture (cs : Input) : Option (SourceFunction × Input) := do
  let (chars,rest) ← take parts cs
  pure (⟨.arrow,chars.map Char.toNat⟩,rest)

theorem spelling {cs f rest} (ok : capture cs = some (f,rest)) :
    ∃ chars, cs = chars ++ rest ∧ take parts cs = some (chars,rest) ∧
      f.spelling = chars.map Char.toNat ∧
      AsyncSourceText.stringify (.literal f.spelling) = some (chars.map Char.toNat) := by
  obtain ⟨⟨chars,xs⟩,hit,finish⟩ := splitBind ok
  cases finish
  exact ⟨chars,take_source hit,hit,rfl,rfl⟩

def plain (line : Bool) (c : Char) (cs : Input) : Option (Token × Input) := do
  let (.plain t,rest) ← Classes.DecimalKeys.Lex.next line c cs | none
  match t.kind with
  | .functionKey _ | .word "var" => none
  | _ => some (t,rest)

def token (line : Bool) (c : Char) (cs : Input) : Option (Token × Input) :=
  match capture (c::cs) with
  | some (f,tail) => some (⟨.functionKey f,line⟩,tail)
  | none => plain line c cs

theorem arrow {line c cs f mark tail}
    (ok : token line c cs = some (⟨.functionKey f,mark⟩,tail)) :
    mark = line ∧ capture (c::cs) = some (f,tail) := by
  rw [token] at ok
  cases matchArrow : capture (c::cs) with
  | some p =>
    obtain ⟨g,rest⟩ := p
    rw [matchArrow] at ok
    cases ok
    exact ⟨rfl,rfl⟩
  | none =>
    rw [matchArrow] at ok
    obtain ⟨⟨d,xs⟩,_,h⟩ := splitBind ok
    cases d with
    | plain t =>
      change (match t.kind with
        | .functionKey _ | .word "var" => none
        | _ => some (t,xs)) = _ at h
      split at h
      · cases h
      · cases h
      · rename_i n _
        cases h
        exact nomatch n _ rfl
    | _ => cases h

def after (line : Bool) (c : Char) := line || c == '\n' || c == '\r'

def scan : Nat → Bool → Input → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs =>
    if whitespace c then scan n (after line c) cs
    else do
      let (t,rest) ← token line c cs
      pure (t :: (← scan n false rest))

inductive Scanned : Bool → Input → Tokens → Prop
  | empty : Scanned line [] []
  | space : whitespace c = true → Scanned (after line c) cs ts → Scanned line (c::cs) ts
  | next : whitespace c = false → token line c cs = some (t,rest) → Scanned false rest ts →
      Scanned line (c::cs) (t::ts)

theorem scanned {n line cs ts} (ok : scan n line cs = some ts) : Scanned line cs ts := by
  induction n generalizing line cs ts with
  | zero => cases cs <;> cases ok;exact .empty
  | succ n ih =>
    cases cs with
    | nil => cases ok;exact .empty
    | cons c xs =>
      cases white : whitespace c with
      | true => rw [scan,white] at ok; exact .space white (ih ok)
      | false =>
        rw [scan,white] at ok
        obtain ⟨⟨_,_⟩,word,r⟩ := splitBind ok
        obtain ⟨_,tail,r⟩ := splitBind r
        cases r
        exact .next white word (ih tail)

def lex (body : String) : JsProof.Result Tokens :=
  match scan ((bytes body).length+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported async computed property token"

theorem source {body ts} (ok : lex body = .ok ts) : Scanned false (bytes body) ts := by
  unfold lex at ok
  cases seen : scan ((bytes body).length+1) false (bytes body) with
  | none => rw [seen] at ok; cases ok
  | some => rw [seen] at ok; cases ok; exact scanned seen

end JsProof.Test262.ComputedAsync
