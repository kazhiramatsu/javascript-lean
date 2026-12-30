import ObjectDateEnglishHost
import Test262DateCalendarReads

/-! The epoch value is created once. Native English display parsing
requires a host law. The ISO branch is independent of that law. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
namespace JsProof.Test262.DateRoundTrip
open Objects Objects.Dates DateDisplayRealm
open English (Host epoch display)
open GeneratorMeta (V key)
open Values (Text Number)

inductive Format where
  | localText | universal | iso
  deriving Lean.ToExpr

structure Row where
  form : Format
  same : Bool
  deriving Lean.ToExpr

abbrev Program := List Row
def check (p : Program) := p.all Row.same

structure Policy (p : Host) : Prop where
  parses : English.Agrees p
  fits : Text.Representable (display (p.name 0) .full)

def omitted : Host := ⟨fun _ => none,English.nativeReader⟩

theorem concrete : Policy omitted :=
  ⟨English.admits _,Strings.allowed_iff.mp rfl⟩

def isoText := Temporal.Options.ascii "1970-01-01T00:00:00.000Z"

theorem isoResult (pre : Ready w) (obj : DateRealm.Holds realm w i epoch) :
    ISORead w i isoText ∧ StaticParse w isoText epoch :=
  ⟨pre.isoRead obj rfl,pre.parsed (Canonical.parsed rfl)⟩

structure Native (host : Host) (w : World Unit) (i : ObjectId) (m : Display.Style)
    (s : Text) : Prop where
  lookup : IntrinsicOwn.Reads w.heap 0 (key "parse") (.object 23)
  callable : realm.calls 23 = true
  selected : Resolves w i m
  rendered : Display.Steps m (host.name 0) w (.object i) (.normal (.primitive (.text s)),w.heap)
  decoded : English.Parsed (English.classify s) s 0
  parsed : host.native s = .ofInt 0

theorem native {host w i m s} (law : Policy host) (pre : Ready w)
    (obj : DateRealm.Holds realm w i epoch)
    (mode : m = .full ∨ m = .universal)
    (spelling : Display.render m (host.name 0) epoch = some s)
    (decoded : English.decode s = some 0) : Native host w i m s :=
  ⟨IntrinsicOwn.HasSlot.read pre.parse,rfl,pre.resolves obj _,
    Display.sound (Display.present obj.slot spelling),English.parse_iff.mp decoded,
    law.parses m 0 s 0 mode obj.valid spelling decoded⟩

inductive Answer (host : Host) (w : World Unit) (i : ObjectId) : Format → Number → Prop where
  | localText : Native host w i .full s → Answer host w i .localText (host.native s)
  | universal : Native host w i .universal s → Answer host w i .universal (host.native s)
  | iso : ISORead w i s → StaticParse w s epoch → Answer host w i .iso (Canonical.number epoch)

theorem answer (law : Policy host) (pre : Ready w) (obj : DateRealm.Holds realm w i epoch)
    (format : Format) : Answer host w i format (.ofInt 0) := by
  cases format with
  | localText =>
    have a := native law pre obj (.inl rfl) (English.local_display law.fits) (English.local_round _)
    rw [← a.parsed]
    exact .localText a
  | universal =>
    have a := native law pre obj (.inr rfl) (English.utc_display _) English.utc_round
    rw [← a.parsed]
    exact .universal a
  | iso =>
    have a := isoResult pre obj
    exact .iso a.1 a.2

inductive Runs (host : Host) (w : World Unit) (i : ObjectId) : Program → Prop where
  | done : Runs host w i []
  | step : DateValueSlot.ValueRead realm 18 w i epoch → Answer host w i a.form x →
      (Canonical.number epoch).sameValue x = a.same → Runs host w i rest → Runs host w i (a::rest)

theorem run (law : Policy host) (pre : Ready w) (obj : DateRealm.Holds realm w i epoch)
    (ok : check p = true) : Runs host w i p := by
  induction p with
  | nil => exact .done
  | cons a rest ih =>
    rw [check,List.all_cons,Bool.and_eq_true] at ok
    exact .step (pre.valueRead obj) (answer law pre obj a.form)
      (((Number.sameValue_iff _ _).mpr rfl).trans ok.1.symm) (ih ok.2)

def Completed (host : Host) (p : Program) := TimeClip.Clips .posZero epoch ∧
  ∃ i w, DateRealm.Created realm initial epoch i w ∧ Runs host w i p

theorem completed (law : Policy host) (ok : check p = true) : Completed host p := by
  obtain ⟨_,_,made⟩ := DateRealm.create ready.base (e := epoch) (by change -limit ≤ 0 ∧ 0 ≤ limit; decide)
  exact ⟨TimeClip.run_iff.mp TimeClip.zero.2,_,_,made,run law (ready.keep made.extendsOld) made.holds ok⟩

def Verified (p : Program) := Completed omitted p ∧ ∀ host, Policy host → Completed host p

theorem verified {p} (ok : check p = true) : Verified p :=
  ⟨completed concrete ok,fun _ law => completed law ok⟩

end JsProof.Test262.DateRoundTrip
