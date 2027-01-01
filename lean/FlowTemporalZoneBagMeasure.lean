import FlowTemporalZoneBagBlank

/-!
A measured result requires a genuine World.create transition. The
legacy Measured relation allows any heap satisfying World.Created.
Check the selected observation only after allocation, and prove
that any legacy success can be rebuilt on a live world.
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
  {zs zt zu : Zones} {global : Object} {k : TemporalZoneBag.Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}


def observed (r : Realm) (dur : Duration) (i : ObjectId) :
    TemporalZoneBag.Goal → TemporalWorld.Code S Unit
  | .completes => .done ()
  | .blank => TemporalWorld.seq (ensure (blank dur)) (readBlank r i)
  | _ => .blocked "unexpected duration assertion"

inductive Observed (dur : Duration) (i : ObjectId) (w : World S) :
    TemporalZoneBag.Goal → Prop where
  | plain : Observed dur i w .completes
  | checked : blank dur = true → Blank w i → Observed dur i w .blank

theorem observed_iff : Runs sys (observed r dur i goal) w () t ↔ Observed dur i w goal ∧ w = t := by
  cases goal with
  | completes =>
    exact ⟨(fun h => by cases h;exact ⟨.plain,rfl⟩),fun ⟨_,eq⟩ => by cases eq;exact .done⟩
  | blank =>
    rw [observed,TemporalTransferComposition.reads ensure_iff,blank_iff]
    constructor
    · exact fun ⟨ok,seen,same⟩ => ⟨.checked ok seen,same⟩
    · rintro ⟨given,same⟩
      cases given with
      | checked ok seen => exact ⟨ok,seen,same⟩
  | raises | label | equal | zero =>
    exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩

def measure (r : Realm) (k : TemporalZoneBag.Kind) (p : Point) (n : Int)
    (goal : TemporalZoneBag.Goal) : TemporalWorld.Code S Unit :=
  match difference k p n with
  | none => .blocked "unrepresentable zoned time difference"
  | some dur =>
    (TemporalFields.create r.prototype (.duration dur)).bind fun i => observed r dur i goal

def Measurement (r : Realm) (k : TemporalZoneBag.Kind) (p : Point) (n : Int)
    (goal : TemporalZoneBag.Goal) (w t : World S) :=
  ∃ dur i, difference k p n = some dur ∧ w.create r.prototype (.duration dur) = some (i,t) ∧
    Observed dur i t goal

theorem measure_iff : Runs sys (measure r k p n goal) w () t ↔ Measurement r k p n goal w t := by
  unfold measure
  constructor
  · intro ran
    cases hit : difference k p n with
    | none => rw [hit] at ran;cases ran
    | some dur =>
      rw [hit] at ran
      obtain ⟨i,_,alloc,last⟩ := Runs.bind_iff.mp ran
      obtain ⟨ok,rfl⟩ := observed_iff.mp last
      exact ⟨dur,i,hit,(TemporalFields.create_iff.mp alloc).1,ok⟩
  · rintro ⟨dur,i,hit,made,seen⟩
    rw [hit]
    exact Runs.bind_iff.mpr ⟨i,t,Runs.action_iff.mpr made,observed_iff.mpr ⟨seen,rfl⟩⟩

theorem measured (ok : Measurement r k p n goal w t) : Measured r k p n w t goal := by
  obtain ⟨dur,i,hit,made,seen⟩ := ok
  have creat := (TemporalFields.create_iff (sys:=TemporalWorld.system)).mp (Runs.action_iff.mpr made)
  cases seen with
  | plain => exact .plain (Exact.computed hit) creat.2
  | checked yes read => exact .checked (Exact.computed hit) creat.2 yes read

theorem measured_frame (old : Measured r k p n w t goal) : w.extendsHeap t := by
  cases old with
  | plain _ made | checked _ made => exact made.2.2.2.2.2.2

theorem remeasure {r₀ : Realm} {w₀ t₀ : World T}
    (live : State r k w) (old : Measured r₀ k p n w₀ t₀ goal) :
    ∃ t, Measurement r k p n goal w t := by
  cases old with
  | plain val _ =>
    obtain ⟨i,t,made,_⟩ := World.created w r.prototype (v:=.duration _) val.valid
    exact ⟨t,_,i,difference_iff.mpr val,made,.plain⟩
  | checked val _ yes _ =>
    obtain ⟨i,t,made,c⟩ := World.created w r.prototype (v:=.duration _) val.valid
    exact ⟨t,_,i,difference_iff.mpr val,made,.checked yes
      (TemporalZoneBag.readBlank (live.later c.2.2.2.2.2.2) c yes)⟩

end JsProof.Test262.TemporalZoneBagComposition
