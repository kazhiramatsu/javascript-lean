import Test262BufferBrandRun
import Test262RuntimeLex
import Test262Source

/-!
Retain trivia line boundaries at return and the loop's postfix increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBrand
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Test262.GeneratorMeta (World key str num flag fn hidden objectProto functionProto)

open JsProof.Test262.Runtime (Lexeme Tokens)

def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '<','!'::_ => none
  | '<',rest => some (.symbol (.word "<"),rest)
  | '?',rest => some (.symbol (.word "?"),rest)
  | '|','|'::'='::_ => none
  | '|','|'::rest => some (.symbol (.word "||"),rest)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _, _, [] => some []
  | 0, _, _ => none
  | fuel+1, line, c :: cs => do
    let (part, more) ← extra line c cs
    let tail ← scan fuel part.after more
    return part.emit line tail

def lex (body : String) : JsProof.Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => JsProof.reject "immutable-buffer-brand" "unsupported token"

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | cons : extra line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scan_sound {fuel line body ts} (h : scan fuel line body = some ts) :
    Scanned line body ts := by
  induction fuel generalizing line body ts with
  | zero =>
    cases body with
    | nil => cases h; exact .done
    | cons => cases h
  | succ fuel ih =>
    cases body with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : extra line c cs with
      | none => simp [scan,step] at h
      | some pair =>
        obtain ⟨part,more⟩ := pair
        cases next : scan fuel part.after more with
        | none => simp [scan,step,next] at h
        | some us =>
          simp [scan,step,next] at h
          subst ts
          exact .cons step (ih next)

theorem scanned {s ts} (ok : lex s = .ok ts) : Scanned false (bytes s) ts := by
  unfold lex at ok
  dsimp only at ok
  cases hit : scan ((bytes s).length+1) false (bytes s) with
  | none => rw [hit] at ok; cases ok
  | some r => rw [hit] at ok; cases ok; exact scan_sound hit


namespace Read

def txt (s : String) := Lexeme.str (GeneratorMeta.ascii s)

def take (restricted : Bool) : List Lexeme → Tokens → Option Tokens
  | [], ts => some ts
  | e :: es, t :: ts => do
    guard (t.lexeme = e)
    guard (!(t.line && (restricted || decide (e = .increment))))
    take (decide (e = .word "return")) es ts
  | _ :: _, [] => none

theorem consumed {es ts rest restricted} (h : take restricted es ts = some rest) :
    ts.map Runtime.Token.lexeme = es ++ rest.map Runtime.Token.lexeme := by
  induction es generalizing ts restricted with
  | nil => cases h; rfl
  | cons e es ih =>
    cases ts with
    | nil => cases h
    | cons t ts =>
      rw [take] at h
      by_cases same : t.lexeme = e
      · rw [same] at h
        obtain ⟨_,_,h⟩ := GeneratorMeta.unpack h
        obtain ⟨_,_,h⟩ := GeneratorMeta.unpack h
        rw [List.map_cons,same,ih h]
        rfl
      · have no : (guard (t.lexeme = e) : Option Unit) = none := by
          simp only [guard,ite_eq_right same]
          rfl
        rw [no] at h
        cases h

end Read

end JsProof.Test262.BufferBrand
