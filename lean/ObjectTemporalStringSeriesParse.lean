import ObjectTemporalStringSeriesPoint

/-!
Interpret well-formed offsets and valid annotations separately. A
recognized subminute zone invalidates even an Instant. Unsupported
inputs have no derivation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.StringSeries
open Values (Number Text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)

def subminute (s : Text) : Bool :=
  match ZoneString.split s with
  | some (_,some key) =>
    (ZoneString.seconds key).isSome && !ISO.zoneOK key
  | _ => false

/-- Only a bracketed identifier is subject to the ban on seconds. A
    numeric offset before the brackets allows seconds and fractions. -/
theorem subminute_invalid {s : Text} (h : subminute s = true) :
    ∃ raw key, ZoneString.split s = some (raw,some key) ∧
      (ZoneString.seconds key).isSome = true ∧ ISO.zoneOK key = false := by
  unfold subminute at h
  split at h
  · rw [Bool.and_eq_true,Bool.not_eq_true'] at h
    exact ⟨_,_,by assumption,h⟩
  · cases h

def resolve (zoned ignore : Bool) (d : Date) (t : Time) (off : ISO.Offset) (tags : ISO.Tags) :
    Option Result :=
  if zoned then
    match tags.zone with
    | none => some (.invalid .noAnnotation)
    | some name =>
      if tags.iso then
        match ZoneString.identifier name with
        | some (.valid z) => zonedTime ignore d t z off
        | _ => none
      else none
  else instant (d.utc t) off

def goal (zoned : Bool) : ISO.Goal := if zoned then .zonedDateTime else .instant

def parse (zoned ignore : Bool) (s : Text) : Option Result :=
  if subminute s then some (.invalid .subminute)
  else
    match ISO.inspectFor (goal zoned) s with
    | .error _ => none
    | .ok _ =>
      match ISO.full true (s.takeWhile (· != 91)), ISO.tags {} .date s with
      | some ⟨some d,some t,off⟩,some a => resolve zoned ignore d t off a
      | _,_ => none

inductive Parsed (zoned ignore : Bool) (s : Text) : Result → Prop
  | sub {raw name} (split : ZoneString.split s = some (raw,some name))
      (seconds : (ZoneString.seconds name).isSome = true) (illegal : ISO.zoneOK name = false) :
      Parsed zoned ignore s (.invalid .subminute)
  | date {state d t off tags out} (clear : subminute s = false)
      (syntaxOK : ISO.inspectFor (goal zoned) s = .ok state)
      (parts : ISO.full true (s.takeWhile (· != 91)) = some ⟨some d,some t,off⟩)
      (annotations : ISO.tags {} .date s = some tags)
      (interpret : resolve zoned ignore d t off tags = some out) :
      Parsed zoned ignore s out

theorem parsed_iff {zoned ignore : Bool} {s out} :
    parse zoned ignore s = some out ↔ Parsed zoned ignore s out := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · next yes =>
      obtain ⟨_,_,cut,p,q⟩ := subminute_invalid yes
      cases h
      exact .sub cut p q
    · next no =>
      split at h <;> try cases h
      next ok =>
        split at h
        · next hit tags => exact .date (Bool.eq_false_iff.mpr no) ok hit tags h
        · cases h
  · intro h
    cases h with
    | sub cut seconds no =>
      have fail : subminute s = true := by rw [subminute,cut]; exact Bool.and_eq_true_iff.mpr ⟨seconds,by rw [no];rfl⟩
      rw [parse,fail];rfl
    | date clear ok hit tags result =>
      rw [parse,clear,ok,hit,tags]
      exact result

theorem unique {zoned ignore : Bool} {s a b} (x : Parsed zoned ignore s a)
    (y : Parsed zoned ignore s b) : a = b :=
  Option.some.inj ((parsed_iff.mpr x).symm.trans (parsed_iff.mpr y))

theorem instant_ignores_annotations (ignore : Bool) (d : Date) (t : Time)
    (off : ISO.Offset) (a b : ISO.Tags) :
    resolve false ignore d t off a = resolve false ignore d t off b := rfl

end JsProof.Objects.Temporal.StringSeries
