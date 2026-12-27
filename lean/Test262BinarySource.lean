import Test262NumeralLex

/-!
Source retention for ordinary functions in a host that exposes source.
The operator scanner annotates the keyword with its verbatim ASCII
spelling through the closing brace. It still lexes the body and parses
every token. Quotes, comments and nested braces disable the annotation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open JsProof.Test262.Runtime (Input)
namespace FunctionText

def allowed (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') ||
    c == '_' || c == '$' || c == '(' || c == ')' || c == '.' || c == ';' ||
    c == '+' || c == '-' || c == ' ' || c == '\n' || c == '\r' || c == '\t'

def capture (opened : Bool) : Input → Option Input
  | [] => none
  | c::cs =>
    if c == '}' then (if opened then some [c] else none)
    else if c == '{' then (if opened then none else (capture true cs).map (c :: ·))
    else if allowed c then (capture opened cs).map (c :: ·)
    else none

inductive Slice : Bool → Input → Input → Prop where
  | stop : (c == '}') = true → Slice true (c::cs) [c]
  | start : (c == '}') = false → (c == '{') = true →
      Slice true cs tail → Slice false (c::cs) (c::tail)
  | next : (c == '}') = false → (c == '{') = false → allowed c = true →
      Slice opened cs tail → Slice opened (c::cs) (c::tail)

theorem Slice.read (s : Slice opened cs prefixBytes) :
    capture opened cs = some prefixBytes := by
  induction s with
  | stop close => rw [capture,close]; rfl
  | start close left _ ih => rw [capture,close,left,ih]; rfl
  | next close left ok _ ih => rw [capture,close,left,ok,ih]; rfl

theorem captured (ok : capture opened cs = some prefixBytes) :
    Slice opened cs prefixBytes := by
  induction cs generalizing opened prefixBytes with
  | nil => cases ok
  | cons c cs ih =>
    rw [capture] at ok
    cases close : c == '}' <;> rw [close] at ok
    case true =>
      cases opened <;> cases ok
      exact .stop close
    cases left : c == '{' <;> rw [left] at ok
    case true =>
      cases opened with
      | true => cases ok
      | false =>
        cases v : capture true cs with
        | none => rw [v] at ok; cases ok
        | some tail => rw [v] at ok; cases ok; exact .start close left (ih v)
    cases test : allowed c <;> rw [test] at ok
    · cases ok
    cases v : capture opened cs with
    | none => rw [v] at ok; cases ok
    | some tail => rw [v] at ok; cases ok; exact .next close left test (ih v)

theorem Slice.verbatim (s : Slice opened cs raw) : ∃ rest, cs = raw ++ rest := by
  induction s with
  | stop => exact ⟨_,rfl⟩
  | start _ _ _ ih | next _ _ _ _ ih =>
    obtain ⟨rest,rfl⟩ := ih
    exact ⟨rest,rfl⟩

def token (tail : Input) : String :=
  match capture false tail with
  | some raw => String.ofList (['f','u','n','c','t','i','o','n'] ++ raw)
  | none => "function"

def recognizes (name : String) : Bool :=
  match bytes name with
  | 'f'::'u'::'n'::'c'::'t'::'i'::'o'::'n'::rest =>
    rest.isEmpty || (rest.reverse.head?.any fun c => c == '}')
  | _ => false

def spelling (name : String) : Option (List Nat) :=
  if name = "function" then none else some ((bytes name).map Char.toNat)

theorem token_origin (saved : token t ≠ "function") :
    ∃ raw rest, Slice false t raw ∧ t = raw ++ rest ∧
      token t = String.ofList (['f','u','n','c','t','i','o','n'] ++ raw) := by
  unfold token at *
  cases e : capture false t with
  | none => rw [e] at saved; exact False.elim (saved rfl)
  | some raw =>
    have s := captured e
    obtain ⟨rest,eq⟩ := s.verbatim
    exact ⟨raw,rest,s,eq,rfl⟩

end FunctionText

end JsProof.Test262.BinaryScript
