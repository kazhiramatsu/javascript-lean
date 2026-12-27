import ObjectTemporalDateSyntax

/-!
The common rejection stage classifies annotation keys. To construct a
value also check every annotation's contents. A syntactically valid zone
name need not be available in the host database when the requested
operation ignores it. ZonedDateTime construction below uses zero-offset
zones only.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.ISO
open Values

def alpha (u : Nat) : Bool := lower u || decide (65 ≤ u ∧ u ≤ 90)
def zoneStart (u : Nat) : Bool := alpha u || u == 46 || u == 95
def zonePart (u : Nat) : Bool := zoneStart u || decimal u || u == 43 || u == 45

/-- Separators cannot be leading, doubled or trailing. -/
def components (first rest : Nat → Bool) (sep : Nat) : Bool → Text → Bool
  | next,[] => !next
  | true,u::us => first u && components first rest sep false us
  | false,u::us =>
    if u == sep then components first rest sep true us
    else rest u && components first rest sep false us

def zoneName := components zoneStart zonePart 47 true
def alphanumeric (u : Nat) : Bool := alpha u || decimal u
def valueOK := components alphanumeric alphanumeric 45 true

def zoneOffset (xs : Text) : Option Int := do
  let (neg,t) ← sign xs
  let (h,t) ← two t
  let m ← match t with
    | [] => some 0
    | _ => do
      let (m,[]) ← two (match t with | 58::rest => rest | _ => t) | none
      some m
  guard (h < 24 ∧ m < 60)
  let mins : Int := h * 60 + m
  return if neg then -mins else mins

def zoneOK (xs : Text) := zoneName xs || (zoneOffset xs).isSome

structure Tags where
  zone : Option Text := none
  calendar : Option Text := none
  deriving Repr, Lean.ToExpr

def withoutFlag : Text → Text
  | 33::xs => xs
  | xs => xs

def record (s : Tags) (body : Text) : Option Tags :=
  let xs := withoutFlag body
  match note body with
  | .zone =>
    if zoneOK xs then some {s with zone := some xs} else none
  | .tagged _ k =>
    match xs.drop k.length with
    | 61::value =>
      if keyOK k && valueOK value then
        if k = calendarKey then some {s with calendar := s.calendar <|> some value}
        else some s
      else none
    | _ => none

def tags : Tags → Cursor → Text → Option Tags
  | _,.inside _,[] => none
  | s,_,[] => some s
  | _,.date,93::_ => none
  | s,.date,91::xs | s,.between,91::xs => tags s (.inside []) xs
  | s,.date,_::xs => tags s .date xs
  | _,.between,_::_ => none
  | _,.inside _,91::_ | _,.inside [],93::_ => none
  | s,.inside rev,93::xs => do
    let next ← record s rev.reverse
    tags next .between xs
  | s,.inside rev,x::xs => tags s (.inside (x::rev)) xs

def isoId : Text := [105,115,111,56,54,48,49]
def utcId : Text := [85,84,67]
def zeroId : Text := [43,48,48,58,48,48]

def Tags.iso (s : Tags) : Bool :=
  s.calendar.getD isoId == isoId

inductive Zone where
  | utc | zero
  deriving Repr, DecidableEq, Lean.ToExpr

def Zone.id : Zone → Text
  | .utc => utcId
  | .zero => zeroId

def zeroZone (xs : Text) : Option Zone :=
  if xs == utcId then some .utc
  else match zoneOffset xs with
    | some n => if n = 0 then some .zero else none
    | none => none

theorem Zone.id_injective {x y : Zone} (eq : x.id = y.id) : x = y := by
  cases x <;> cases y <;> first | rfl | cases eq

theorem first_calendar (s : Tags) (k : Text) (flag) (xs : Text)
    (matched : note xs = .tagged flag calendarKey) (prior : s.calendar = some k)
    {t} (hit : record s xs = some t) : t.calendar = some k := by
  rw [record,matched] at hit
  dsimp only at hit
  split at hit
  · next =>
    split at hit
    · rw [ite_eq_left rfl,prior] at hit
      cases hit
      rfl
    · cases hit
  · cases hit

end JsProof.Objects.Temporal.ISO
