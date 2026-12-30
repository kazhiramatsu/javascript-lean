import TextValue

/-!
ECMA-402 §6.2.1, Unicode TR35 §3.2, RFC 5646 §2.1.
Necessary conditions on a language tag. Non-private extension bodies are
intentionally *over*-approximated as arbitrary sequences of 2–8 alphanumerics.
In particular repeated 'u' keys are allowed. A successful scan is insufficient
for validity. A failed scan excludes every derivation of this envelope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Language
open Values (Text)

def lower (c : Nat) := if 65 ≤ c ∧ c ≤ 90 then c+32 else c
def letter (c : Nat) := decide (97 ≤ c ∧ c ≤ 122)
def digit (c : Nat) := decide (48 ≤ c ∧ c ≤ 57)
def alphaNum (c : Nat) := letter c || digit c

/-- Split ASCII hyphens only. Even a trailing empty subtag is preserved. -/
def parts : Text → Text × List Text
  | [] => ([], [])
  | c::cs =>
    let (word, rest) := parts cs
    if c = 45 then ([],word::rest) else (lower c::word, rest)

def language (w : Text) :=
  w.all letter && decide (2 ≤ w.length ∧ w.length ≤ 8 ∧ w.length ≠ 4)

def script (w : Text) := decide (w.length = 4) && w.all letter
def region (w : Text) :=
  (decide (w.length = 2) && w.all letter) ||
  (decide (w.length = 3) && w.all digit)
def skip (slot : Text → Bool) : List Text → List Text
  | [] => []
  | w::ws => if slot w then ws else w::ws

def part (w : Text) := w.all alphaNum && decide (0 < w.length ∧ w.length ≤ 8)
def single (w : Text) := decide (w.length = 1) && w.all alphaNum
def variant (w : Text) := w.all alphaNum &&
  (decide (5 ≤ w.length ∧ w.length ≤ 8) ||
    (decide (w.length = 4) && digit (w.headD 0)))
def field (w : Text) := w.all alphaNum && decide (2 ≤ w.length ∧ w.length ≤ 8)
def fresh (w : Text) (ws : List Text) := !(ws.any fun v => decide (v = w))

/-- Phase before the first singleton, or inside an extension. The Bool
means the current extension still needs its first nonempty field. -/
inductive Phase where
  | base (variants : List Text)
  | extension (singles : List Text) (empty : Bool)

def Phase.ready : Phase → Bool
  | .base _ => true
  | .extension _ empty => !empty

def Phase.keys : Phase → List Text
  | .base _ => []
  | .extension xs _ => xs

/-- The 'x' branch consumes the entire remainder. No uniqueness condition
applies inside private-use material, including isolated x/u/t characters. -/
inductive Tail : Phase → List Text → Prop where
  | done {p} (ok : p.ready = true) : Tail p []
  | priv {p ws} (ok : p.ready = true) (some : ws.isEmpty = false)
      (valid : ws.all part = true) : Tail p ([120]::ws)
  | ext {p w ws} (ok : p.ready = true) (one : single w = true)
      (other : w ≠ [120]) (unused : fresh w p.keys = true)
      (rest : Tail (.extension (w::p.keys) true) ws) : Tail p (w::ws)
  | base {vs w ws} (notOne : single w = false) (fits : variant w = true)
      (unused : fresh w vs = true) (rest : Tail (.base (w::vs)) ws) :
      Tail (.base vs) (w::ws)
  | body {ks empty w ws} (notOne : single w = false) (fits : field w = true)
      (rest : Tail (.extension ks false) ws) : Tail (.extension ks empty) (w::ws)

def scan (p : Phase) : List Text → Bool
  | [] => p.ready
  | w::ws =>
    if single w then
      p.ready && (if w = [120] then !ws.isEmpty && ws.all part
      else fresh w p.keys && scan (.extension (w::p.keys) true) ws)
    else match p with
      | .base vs => variant w && fresh w vs && scan (.base (w::vs)) ws
      | .extension ks _ => field w && scan (.extension ks false) ws

theorem Tail.scans {p xs} (h : Tail p xs) : scan p xs = true := by
  induction h with
  | done ok => exact ok
  | priv ok some valid =>
    rw [scan.eq_def]; dsimp only; rw [ite_eq_left (show single [120] = true from rfl),ok,ite_eq_left rfl,some,valid]
    rfl
  | ext ok one other unused _ ih =>
    rw [scan.eq_def]; dsimp only; rw [ite_eq_left one,ok,ite_eq_right other,unused,ih]; rfl
  | base notOne fits unused _ ih =>
    rw [scan.eq_def]; dsimp only; rw [ite_eq_right (by rw [notOne]; decide)]
    rw [fits,unused,ih]; rfl
  | body notOne fits _ ih =>
    rw [scan.eq_def]; dsimp only; rw [ite_eq_right (by rw [notOne]; decide)]
    rw [fits,ih]; rfl

structure Necessary (tag : Text) : Prop where
  primary : language (parts tag).1 = true
  rest : Tail (.base []) (skip region (skip script (parts tag).2))

def rejected (tag : Text) :=
  let (lang, words) := parts tag
  !(language lang && scan (.base []) (skip region (skip script words)))

theorem impossible {tag} (bad : rejected tag = true) : ¬ Necessary tag := by
  intro h
  have eq : rejected tag = false := by
    change (!(language (parts tag).1 && scan (.base [])
      (skip region (skip script (parts tag).2)))) = false
    rw [h.primary,h.rest.scans]; rfl
  rw [eq] at bad
  contradiction

end JsProof.Objects.Intl.Language
