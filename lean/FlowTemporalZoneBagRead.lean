import FlowTemporalZoneBagPeer

/-!
Read the ordinary property bag in specified key order. All fields
before timeZone are read and converted before timeZone itself. Only
a successful time-zone parse proceeds to the year property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBagComposition
open Objects Objects.Temporal TemporalZoneBag
open Values (Number Text)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label Verdict)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound Output record)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
open TemporalWorld (Machine ensure ensure_iff)
open Flow (Runs)
variable {S A T : Type} {sys : Machine S} {w u t h : World S} {r : Realm} {strict : Bool}
  {zs zt zu : Zones} {global : Object} {k : Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}


open TemporalTransferComposition (reads)

def before (j : ObjectId) (d : Civil) (x : Text) : TemporalWorld.Code S Unit :=
  TemporalWorld.seq (TemporalFields.unbranded j) <|
  TemporalWorld.seq (TemporalFields.proceed j (d.bag x) beforeZone)
    (TemporalWorld.checkAt 2 j Part.timeZone.key (text x))

theorem before_iff : Runs sys (before j d x) w () t ↔ Before w j d x ∧ w = t := by
  rw [before,reads TemporalFields.unbranded_iff,reads TemporalFields.proceed_iff,
    TemporalWorld.checkAt_iff]
  exact ⟨fun ⟨a,b,c,eq⟩ => ⟨⟨a,b,c⟩,eq⟩,fun ⟨⟨a,b,c⟩,eq⟩ => ⟨a,b,c,eq⟩⟩

def acceptDate (j : ObjectId) (d : Civil) (x : Text) (z : Zone) : TemporalWorld.Code S Unit :=
  TemporalWorld.seq (TemporalFields.proceed j (d.bag x) [.year]) <|
  TemporalWorld.seq (ensure (d.date.dateTime d.clock)) (ensure (validInstant (d.ns z)))

theorem date_iff : Runs sys (acceptDate j d x z) w () t ↔
    Access w j (d.bag x) [.year] .proceed ∧ d.date.dateTime d.clock = true ∧
      validInstant (d.ns z) = true ∧ w = t := by
  rw [acceptDate,reads TemporalFields.proceed_iff,reads ensure_iff,ensure_iff]

def convert (j : ObjectId) (d : Civil) (x : Text) : TemporalWorld.Code S Verdict :=
  TemporalWorld.seq (before j d x) <|
    match ZoneString.parse x with
    | none => .blocked "unsupported time-zone string"
    | some (.invalid why) => .done (.invalid why)
    | some (.valid z) => TemporalWorld.seq (acceptDate j d x z) (.done (.valid z))

theorem convert_iff : Runs sys (convert j d x) w choice t ↔ Convert w j d x choice ∧ w = t := by
  rw [convert,reads before_iff]
  constructor
  · rintro ⟨prior,ran⟩
    cases ok : ZoneString.parse x with
    | none => rw [ok] at ran;cases ran
    | some v =>
      rw [ok] at ran
      cases v with
      | invalid why =>
        cases ran
        exact ⟨.rejected prior ok,rfl⟩
      | valid z =>
        obtain ⟨_,date,done⟩ := TemporalWorld.seq_iff.mp ran
        obtain ⟨year,valid,ns,rfl⟩ := date_iff.mp date
        cases done
        exact ⟨.accepted prior ok (ZoneString.accepted ok) year (numeric _ _) valid ns recover,rfl⟩
  · rintro ⟨given,rfl⟩
    cases given with
    | rejected prior bad =>
      rw [bad]
      exact ⟨prior,.done⟩
    | accepted prior ok _ year _ valid ns _ =>
      rw [ok]
      exact ⟨prior,TemporalWorld.seq_iff.mpr ⟨_,date_iff.mpr ⟨year,valid,ns,rfl⟩,.done⟩⟩

theorem cutoff {why} (ran : Runs sys (convert j d x) w (.invalid why) t) :
    Part.year ∉ TemporalZoneBag.trace (.invalid why) ∧
      ∀ z, ¬Runs sys (convert j d x) w (.valid z) t := by
  obtain ⟨endAt,other⟩ := stops (convert_iff.mp ran).1
  exact ⟨endAt,fun z ok => other z (convert_iff.mp ok).1⟩

end JsProof.Test262.TemporalZoneBagComposition
