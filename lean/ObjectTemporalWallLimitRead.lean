import ObjectTemporalWallLimitChoice
import ObjectTemporalRegion
import ObjectTemporalStrings

/-!
Keep ISO syntactic validity separate from Instant bounds. Resolve the bracketed identifier under an arbitrary extension of the named-zone table. An absent offset and an explicitly ignored numeric offset both use wall-clock semantics.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.WallLimit
open Values (Number Text)

def accepts (ignore : Bool) : ISO.Offset → Bool
  | .absent => !ignore
  | .numeric _ => ignore
  | .utc => false

structure Reading where
  date : Date
  time : Time
  zone : Text
  offset : ISO.Offset

def Reading.wall (a : Reading) := a.date.utc a.time

def read (s : Text) (ignore : Bool) : Option Reading :=
  match ISO.inspectFor .zonedDateTime s with
  | .error _ => none
  | .ok _ =>
    match ISO.full true (s.takeWhile (· != 91)), ISO.tags {} .date s with
    | some ⟨some d,some t,off⟩,some tags =>
      match tags.zone with
      | some name =>
        if tags.iso && accepts ignore off && d.valid && t.valid then
          (Region.search Region.entries name).map (fun key => ⟨d,t,key,off⟩)
        else none
      | none => none
    | _,_ => none

structure Parsed (host : Region.Host) (s : Text) (ignore : Bool) (a : Reading) : Prop where
  syntaxOK : ∃ state, ISO.inspectFor .zonedDateTime s = .ok state
  fields : ISO.full true (s.takeWhile (· != 91)) = some ⟨some a.date,some a.time,a.offset⟩
  valid : a.date.valid = true ∧ a.time.valid = true
  behavior : accepts ignore a.offset = true
  annotated : ∃ tags name, ISO.tags {} .date s = some tags ∧ tags.iso = true ∧
    tags.zone = some name ∧ host.lookup name = some a.zone ∧
    name.map ISO.lowerASCII = a.zone.map ISO.lowerASCII

theorem parsed {s ignore a} (hit : read s ignore = some a) (host : Region.Host) :
    Parsed host s ignore a := by
  unfold read at hit
  split at hit
  · cases hit
  · rename_i state ok
    split at hit
    · rename_i d t off tags fields details
      split at hit
      · rename_i name key
        split at hit
        · rename_i good
          simp only [Bool.and_eq_true] at good
          cases look : Region.search Region.entries name <;> rw [look] at hit <;> cases hit
          exact ⟨⟨_,ok⟩,fields,⟨good.1.2,good.2⟩,good.1.1.2,
            ⟨_,_,details,good.1.1.1,key,host.covers _ _ look,(Region.found look).2⟩⟩
        · cases hit
      · cases hit
    · cases hit

def check (ignore : Bool) (s : Text) := (read s ignore).any fun a => remote a.wall

theorem checked {s ignore} (ok : check ignore s = true) :
    ∃ a, (∀ host, Parsed host s ignore a) ∧ Boundary a.wall := by
  unfold check at ok
  cases hit : read s ignore <;> rw [hit] at ok
  · cases ok
  · exact ⟨_,parsed hit,boundary (beyond ok)⟩

end JsProof.Objects.Temporal.WallLimit
