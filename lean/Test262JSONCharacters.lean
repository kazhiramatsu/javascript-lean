import TextValue

/-! ECMA-404 §§8–9. Scan a String value after the JavaScript source
has already been decoded. A Unicode escape contributes one UTF-16
unit. Unescaped surrogates retain their units as well. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONGrammar
open Values

inductive Mode where
  | body | slash | hex (after current : Nat)
  deriving Repr

inductive Event where
  | invalid | stop | next (mode : Mode) | unit (code : Nat)
  deriving Repr

def short : Nat → Event
  | 34 => .unit 34
  | 47 => .unit 47
  | 92 => .unit 92
  | 98 => .unit 8
  | 102 => .unit 12
  | 110 => .unit 10
  | 114 => .unit 13
  | 116 => .unit 9
  | 117 => .next (.hex 3 0)
  | _ => .invalid

def hexadecimal (u : Nat) : Option Nat :=
  if 48 ≤ u && u ≤ 57 then some (u-48)
  else if 65 ≤ u && u ≤ 70 then some (u-55)
  else if 97 ≤ u && u ≤ 102 then some (u-87)
  else none

def event (u : Nat) : Mode → Event
  | .body =>
    if u < 32 || u > 65535 then .invalid
    else if u = 34 then .stop
    else if u = 92 then .next .slash
    else .unit u
  | .slash => short u
  | .hex n v =>
    match hexadecimal u with
    | none => .invalid
    | some k =>
      let next := 16*v+k
      match n with
      | 0 => .unit next
      | left+1 => .next (.hex left next)

def quoted : Mode → Text → Option (Text × Text)
  | _,[] => none
  | m,u::us =>
    match event u m with
    | .invalid => none
    | .stop => some ([],us)
    | .next n => quoted n us
    | .unit c => do
      let (tail,rest) ← quoted .body us
      return (c::tail,rest)

inductive Characters : Mode → Text → Text → Text → Prop where
  | stop (close : event u m = .stop) : Characters m (u::us) [] us
  | next (read : event u m = .next n) (more : Characters n us text rest) :
      Characters m (u::us) text rest
  | unit (read : event u m = .unit c) (more : Characters .body us text rest) :
      Characters m (u::us) (c::text) rest

theorem decoded {m cs text rest} (ok : quoted m cs = some (text,rest)) :
    Characters m cs text rest := by
  induction cs generalizing m text with
  | nil => cases ok
  | cons u us ih =>
    rw [quoted] at ok
    cases h : event u m with
    | invalid => rw [h] at ok; cases ok
    | stop => rw [h] at ok; cases ok; exact .stop h
    | next n => rw [h] at ok; exact .next h (ih ok)
    | unit c =>
      rw [h] at ok
      cases tail : quoted .body us with
      | none => rw [tail] at ok; cases ok
      | some body =>
        obtain ⟨value,left⟩ := body
        rw [tail] at ok
        cases ok
        exact .unit h (ih tail)

theorem quoted_iff {m cs text rest} :
    quoted m cs = some (text,rest) ↔ Characters m cs text rest := by
  refine ⟨decoded,?_⟩
  intro h
  induction h with
  | stop close => rw [quoted,close]
  | next read _ ih => rw [quoted,read]; exact ih
  | unit read _ ih => rw [quoted,read,ih]; rfl

end JsProof.Test262.JSONGrammar
