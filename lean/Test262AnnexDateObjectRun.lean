import Test262AnnexDateObjectRealm

/-! The host supplies the result of parsing a non-standard date string.
TimeClip is applied even when the host reports an integer. Calendar
operations below use the shared UTC-host model. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.AnnexDateObject
open Objects Objects.Dates
open AnnexDate (table Ready)
open AnnexDateYear (W Operation perform Performed)
open GeneratorMeta (V key str num ascii)
open Objects.Assign (bind_some_iff)
open AnnexDate (clipField YearRead ValueRead Built build)
open AnnexDateYear (Year change Changed)
open DateRealm (Created Holds)

abbrev Host := Values.Text → Epoch
abbrev Program := Operation

def readAt (host : Host) := clipField (host text)
def Assumption (host : Host) := host text = .invalid

theorem nonstandard :
    text.head? = some 91 ∧ ¬(48 ≤ (91 : Nat) ∧ (91 : Nat) ≤ 57) ∧
    (91 : Nat) ≠ 43 ∧ (91 : Nat) ≠ 45 := by decide

theorem valid (host : Host) : (readAt host).Valid := by
  unfold readAt
  cases host text with
  | invalid => trivial
  | finite n => exact Epoch.clipped n

def Initialized (host : Host) (i : ObjectId) (w : W) :=
  Converted ∧ Created table.realm allocated (readAt host) i w ∧ Ready w

theorem started (host : Host) : ∃ i w, Initialized host i w := by
  obtain ⟨i,w,created⟩ := DateRealm.create converted.ready.base.base (valid host)
  exact ⟨i,w,converted,created,converted.ready.preserved created.extendsOld⟩

def AtHost (host : Host) (p : Program) :=
  ∃ i w t, Initialized host i w ∧ Performed w i (readAt host) p t ∧ Ready t

def checkAt (host : Host) (p : Program) := perform (readAt host) p

theorem verifiedAt {host p} (ok : checkAt host p = some true) : AtHost host p := by
  obtain ⟨i,w,h⟩ := started host
  obtain ⟨t,result,after⟩ := AnnexDateYear.performed h.2.2 h.2.1.holds ok
  exact ⟨i,w,t,h,result,after⟩

def check (p : Program) := (perform .invalid p).getD false

def Verified (p : Program) := ∀ host : Host, Assumption host → AtHost host p

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  intro host compat
  apply verifiedAt
  unfold checkAt readAt
  rw [compat]
  change perform .invalid p = some true
  unfold check at ok
  cases hit : perform .invalid p with
  | none => rw [hit] at ok; cases ok
  | some b => rw [hit] at ok; exact congrArg some ok

/-! Stop at the first failing assertion. There is no later stored-value
observation after an unexpected method result. -/
inductive Unexpected (w : W) (i : ObjectId) (e : Epoch) : Program → W → Prop
  | get : YearRead w i e y →
      DateFields.Numbered k.expected wanted →
      (DateFields.result y).sameValue wanted ≠ k.same → Unexpected w i e (.get k) w
  | saved : Built xs expected → Created table.realm w expected j u → ValueRead u j expected →
      Changed u i e arg x t →
      (DateFields.result x).sameValue (DateFields.result expected) ≠ a →
      Unexpected w i e (.saved xs arg a b) t

def Mismatch (host : Host) (p : Program) :=
  ∃ i w t, Initialized host i w ∧ Unexpected w i (readAt host) p t ∧ Ready t

theorem wrongRead {host : Host} {k : AnnexDateYear.Comparison} {y wanted}
    (read : LegacyYear.getYear (readAt host) = some y)
    (value : DateFields.number k.expected = some wanted)
    (ne : (DateFields.result y).sameValue wanted ≠ k.same) : Mismatch host (.get k) := by
  obtain ⟨i,w,h⟩ := started host
  exact ⟨i,w,w,h,.get (AnnexDate.year_read h.2.2 h.2.1.holds read)
    (DateFields.numbered value) ne,h.2.2⟩

theorem wrongWrite {host : Host} {xs expected arg x a b}
    (built : build xs = some expected) (write : change (readAt host) arg = some x)
    (ne : (DateFields.result x).sameValue (DateFields.result expected) ≠ a) :
    Mismatch host (.saved xs arg a b) := by
  obtain ⟨i,w,h⟩ := started host
  obtain ⟨j,u,built,created,ready'⟩ := AnnexDate.start h.2.2 built
  have left := AnnexDate.keep h.2.1.holds created.extendsOld
  obtain ⟨change,final,_⟩ := AnnexDateYear.changed ready' left write
  exact ⟨i,w,_,h,.saved built created (AnnexDate.value_read ready' created.holds) change ne,final⟩

end JsProof.Test262.AnnexDateObject
