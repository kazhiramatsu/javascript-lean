import ObjectTemporalObservation

/-!
Range-sensitive conversion, with the wall date kept separate from the
balanced instant. The fixed-offset fragment covers UTC and minute zones
with matching numeric offsets. InterpretISODateTimeOffset checks the
unbalanced date first only in the prefer and reject branches with an
explicit numeric offset.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.ISO.Bounds
open Values

inductive Policy where
  | use | ignore | prefer | reject
  deriving DecidableEq, Repr, Lean.ToExpr

def Policy.checkWall : Policy → Bool
  | .use | .ignore => false
  | .prefer | .reject => true

private def asciiOption (s : String) : Text := s.toByteArray.data.toList.map UInt8.toNat

def Policy.read (x : Text) : Option Policy :=
  if x == asciiOption "use" then some .use
  else if x == asciiOption "ignore" then some .ignore
  else if x == asciiOption "prefer" then some .prefer
  else if x == asciiOption "reject" then some .reject
  else none

/-- The zone key is independent of the UTC coordinate stored in the
    heap. In particular, UTC has no numeric identifier. -/
structure Stamp where
  payload : Payload
  zone : Option Int := none
  wall : Option Date := none
  deriving Repr, Lean.ToExpr

def inDays (d : Date) : Bool := decide (d.epochDays.natAbs ≤ 100000000)

def Stamp.wallOK (x : Stamp) : Bool := x.wall.all inDays

def Stamp.valid (x : Stamp) : Bool := x.wallOK && x.payload.valid

def zoneKey (key : Text) : Option (Option Int) :=
  if key = utcId then some none else (zoneOffset key).map some

def zoneNS (key : Option Int) : Int := (key.getD 0) * 60 * nsPerSecond

def Stamp.fixed (d : Date) (t : Time) (zone : Option Int) (delta : Int) (p : Policy) : Stamp :=
  ⟨.zonedUTC (d.utc t - delta),zone,if p.checkWall then some d else none⟩

def fixedTime (d : Date) (t : Time) (key : Option Int) (p : Policy) :
    Offset → Option Stamp
  | .utc => some ⟨.zonedUTC (d.utc t),key,none⟩
  | .absent => some ⟨.zonedUTC (d.utc t - zoneNS key),key,none⟩
  | .numeric delta =>
    if delta = zoneNS key then some (Stamp.fixed d t key delta p) else none

def prepare (f : Fields) (a : Tags) (p : Policy) : Family → Option Stamp
  | .instant => do
    let d ← f.date
    let t ← f.time
    return {payload := .instant (d.utc t - f.offset.value)}
  | .date => do
    guard a.iso
    return {payload := .date (← f.date)}
  | .dateTime => do
    guard a.iso
    return {payload := .dateTime (← f.date) (f.time.getD {})}
  | .yearMonth => do
    guard a.iso
    let d ← f.date
    return {payload := .yearMonth {d with day := 1}}
  | .zonedDateTime => do
    guard a.iso
    let d ← f.date
    let t ← f.time
    let key ← zoneKey (← a.zone)
    fixedTime d t key p f.offset
  | _ => none

def read (family : Family) (src : Text) (p : Policy := .reject) : Option Stamp :=
  match target family with
  | none => none
  | some g =>
    match inspectFor g src with
    | .error _ => none
    | .ok _ =>
      match fields g (src.takeWhile (· != 91)),tags {} .date src with
      | some f,some a =>
        if f.complete g then
          match prepare f a p family with
          | some stamp => if stamp.payload.family = family then some stamp else none
          | none => none
        else none
      | _,_ => none

structure Decoded (family : Family) (src : Text) (p : Policy) (v : Stamp) : Prop where
  grammar : ∃ g state f a, target family = some g ∧ inspectFor g src = .ok state ∧
    fields g (src.takeWhile (· != 91)) = some f ∧ tags {} .date src = some a ∧
    f.complete g = true ∧ prepare f a p family = some v
  brand : v.payload.family = family

variable {family : Family} {src : Text} {p : Policy} {v : Stamp}

theorem decoded (ok : read family src p = some v) : Decoded family src p v := by
  unfold read at ok
  split at ok <;> try cases ok
  next g goal =>
    split at ok <;> try cases ok
    next state accepted =>
      split at ok <;> try cases ok
      next f a dateHit tagsHit =>
        split at ok <;> try cases ok
        next complete =>
          split at ok <;> try cases ok
          next stamp done =>
            split at ok <;> try cases ok
            next brand => exact ⟨⟨_,_,_,_,goal,accepted,dateHit,tagsHit,complete,done⟩,brand⟩

theorem Decoded.reads (h : Decoded family src p v) : read family src p = some v := by
  obtain ⟨⟨g,state,f,a,goal,accepted,dateHit,tagsHit,complete,done⟩,brand⟩ := h
  simp only [read,goal,accepted,dateHit,tagsHit,complete,ite_true,done,brand]

theorem Decoded.unique {x : Stamp} (h : Decoded family src p v) (k : Decoded family src p x) :
    v = x := Option.some.inj (h.reads.symm.trans k.reads)

end JsProof.Objects.Temporal.ISO.Bounds
