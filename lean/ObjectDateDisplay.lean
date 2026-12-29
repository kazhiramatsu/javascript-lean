import ObjectDateDisplayFields
import ObjectStringConversion

/-!
ECMA-262 §§21.4.4.35, 21.4.4.41–43. The missing-slot error and
invalid-date text are independent of the host's time zone and suffix.
Only the finite local cases use the UTC host policy.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Dates.Display
open Values (Text)
open Temporal.Options (ascii)

def invalid := ascii "Invalid Date"

def render (m : Style) (tz : Option Text) : Epoch → Option Text
  | .invalid => some invalid
  | .finite n => do
    let f ← fields n
    let s := spell f tz m
    if Strings.allowed s then return s else none

inductive Rendered (m : Style) (tz : Option Text) : Epoch → Text → Prop where
  | bad : Rendered m tz .invalid invalid
  | finite : Extracted n f c → s = spell f tz m → Text.Representable s →
      Rendered m tz (.finite n) s

theorem rendered {m tz e s} (ok : render m tz e = some s) : Rendered m tz e s := by
  cases e with
  | invalid => cases ok; exact .bad
  | finite n =>
    rw [render] at ok
    obtain ⟨f,hit,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,read⟩ := extracted hit
    dsimp only at ok
    cases test : Strings.allowed (spell f tz m) with
    | false => rw [test] at ok; cases ok
    | true => rw [test] at ok; cases ok; exact .finite read rfl (Strings.allowed_iff.mp test)

variable {S : Type} {w : World S} {v : Value} {m : Style} {tz : Option Text}

def run (m : Style) (tz : Option Text) (w : World S) (v : Value) :
    Option (Outcome S Value) :=
  match w.slot v with
  | none => some (.typeError,w.heap)
  | some (_,e) => (render m tz e).map fun s => (.normal (.primitive (.text s)),w.heap)

inductive Steps (m : Style) (tz : Option Text) (w : World S) (v : Value) :
    Outcome S Value → Prop where
  | missing : w.slot v = none → Steps m tz w v (.typeError,w.heap)
  | present : w.slot v = some (i,e) → Rendered m tz e s →
      Steps m tz w v (.normal (.primitive (.text s)),w.heap)

theorem sound {out} (ok : run m tz w v = some out) : Steps m tz w v out := by
  unfold run at ok
  cases hit : w.slot v with
  | none => rw [hit] at ok; cases ok; exact .missing hit
  | some pair =>
    obtain ⟨i,e⟩ := pair
    rw [hit] at ok
    dsimp only at ok
    cases found : render m tz e with
    | none => rw [found] at ok; cases ok
    | some s => rw [found] at ok; cases ok; exact .present hit (rendered found)

theorem present {i e s} (slot : w.internal i = some e)
    (found : render m tz e = some s) :
    run m tz w (.object i) = some (.normal (.primitive (.text s)),w.heap) := by
  rw [run,World.slot,slot];dsimp only [Option.map];rw [found]

theorem bad {i} (slot : w.internal i = some .invalid) (m : Style) (tz : Option Text) :
    Steps m tz w (.object i) (.normal (.primitive (.text invalid)),w.heap) :=
  sound (present slot rfl)

end JsProof.Objects.Dates.Display
