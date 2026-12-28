import ObjectDateCalendar

/-!
Read an integer or NaN in a host whose local offset is always zero.
The same projection covers both the UTC and local readers in that host.
The civil fields must reconstruct the exact input millisecond. NaN has a
normal completion, even though there is no corresponding calendar date.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates

inductive Input where
  | invalid
  | millis (n : Int)
  | fields (p : Parts)
  deriving Repr, Lean.ToExpr

def Input.eval : Input → Option Epoch
  | .invalid => some .invalid
  | .millis n => if exact n then some (Epoch.clip n) else none
  | .fields p => Parts.make {p with year := fullYear p.year}

inductive Construct : Input → Epoch → Prop where
  | invalid : Construct .invalid .invalid
  | millis : exact n = true → Construct (.millis n) (Epoch.clip n)
  | fields {p q : Parts} : q = {p with year := fullYear p.year} →
      q.within = true → exact (q.makeDay * dayMs) = true →
      exact (q.makeDay * dayMs + q.makeTime) = true →
      Construct (.fields p) (Epoch.clip (q.makeDay * dayMs + q.makeTime))

theorem construct {x : Input} {e} (ok : x.eval = some e) : Construct x e ∧ e.Valid := by
  cases x with
  | invalid => cases ok; exact ⟨.invalid,trivial⟩
  | millis n =>
    rw [Input.eval] at ok
    split at ok
    · next h => cases ok; exact ⟨.millis h,Epoch.clipped _⟩
    · cases ok
  | fields p =>
    rw [Input.eval] at ok
    obtain ⟨a,b,c,d,v⟩ := Parts.made ok
    rw [d]
    exact ⟨.fields rfl a b c,Epoch.clipped _⟩

def readUTC : Method → Epoch → Option Epoch
  | .getTime,e => some e
  | .offset,.finite _ => some (.finite 0)
  | .offset,.invalid | .get ..,.invalid => some .invalid
  | .get _ f,.finite n => do
    let p ← decompose n
    return .finite (p.field n f)
  | _,_ => none

inductive ReadUTC : Method → Epoch → Epoch → Prop where
  | getTime : ReadUTC .getTime e e
  | offset : ReadUTC .offset (.finite n) (.finite 0)
  | badOffset : ReadUTC .offset .invalid .invalid
  | badField : ReadUTC (.get utc f) .invalid .invalid
  | field {c : Temporal.Rounding.Civil} : c.date.dateTime c.time = true →
      c.epoch = n * 1000000 → c.time.microsecond = 0 → c.time.nanosecond = 0 →
      ReadUTC (.get utc f) (.finite n) (.finite ((Parts.ofCivil c).field n f))

theorem read_sound {m : Method} {e out} (ok : readUTC m e = some out) :
    ReadUTC m e out := by
  cases m with
  | getTime => cases ok; exact .getTime
  | offset =>
    cases e <;> cases ok
    · exact .badOffset
    · exact .offset
  | get u f =>
    cases e with
    | invalid => cases ok; exact .badField
    | finite n =>
      cases h : decompose n with
      | none => rw [readUTC,h] at ok; cases ok
      | some p =>
        rw [readUTC,h] at ok
        cases ok
        obtain ⟨c,a,b,d,t,rfl⟩ := decomposed h
        exact .field a b d t
  | _ => cases ok

variable {S : Type}

def getter (m : Method) : Body S Epoch := fun _ e _ w =>
  (readUTC m e).map fun v => (.normal v,w)

theorem same_heap {m e out i} {w : World S} (slot : w.internal i = some e)
    (ok : readUTC m e = some out) :
    enter w (.object i) [] (getter m) = some (.normal out,w) ∧ ReadUTC m e out := by
  refine ⟨?_,read_sound ok⟩
  rw [accepted slot,getter,ok]
  rfl

end JsProof.Objects.Dates
