import Test262TemporalWrapRead

/-!
The outer store is reused by every block. The heap and calendar slot
map will flow through the entire program. Only bindings local to a
completed block disappear on exit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrap
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalMove (cal policy)
open TemporalDay (unique)
open TemporalDistance (compute)

def initial (opt : Bool) : Store :=
  let st := ({} : Store).insert cal .calendar
  if opt then st.insert policy .options else st

theorem start (c : Context) (opt : Bool) :
    TemporalMove.run c {} (header opt) = some (initial opt) := by
  cases opt <;> rfl

def okNames (q : Block) : Bool :=
  unique (names q.locals) &&
    (names q.locals).all (fun k => decide (k ≠ cal ∧ k ≠ policy ∧ k ≠ unitKey))

def tests (c : Context) (st : Store) (xs : List Assertion) (label : Text) : Bool :=
  xs.all fun x => (compute c st (x.call label)).isSome

def labels (loop : Bool) := if loop then units else [[]]

def Block.check (c : Context) (opt : Bool) (q : Block) : Bool :=
  okNames q && !q.assertions.isEmpty &&
    q.assertions.all (fun x => x.unit.isNone == q.loop) &&
    match TemporalMove.run c (initial opt) q.locals with
    | none => false
    | some st => (labels q.loop).all (tests c st q.assertions)

def verify (c : Context) (p : Bool × List Block) : Bool :=
  !p.2.isEmpty && p.2.all (Block.check c p.1)

def candidate (body : String) : Bool := Id.run do
  let some c := TemporalDistance.context body | return false
  let some xs := chunks c body | return false
  let some p := assemble (xs.toList.map Prod.snd) | return false
  return verify c p
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j : ObjectId} {d : Amount} {strict opt : Bool} {q : Block}

theorem localNoHoist (ds : List (Key × Start)) :
    TemporalMove.hoist (ds.map fun p => .date p.1 p.2) = false := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem compiled (ok : q.check c opt) :
    okNames q ∧ q.assertions.isEmpty = false ∧
    (∀ x ∈ q.assertions, x.unit.isNone = q.loop) ∧
    ∃ st, TemporalMove.run c (initial opt) q.locals = some st ∧
      ∀ label ∈ labels q.loop, tests c st q.assertions label := by
  obtain ⟨h,good⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h,unitsOK⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨names,ne⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨names,?_,?_,?_⟩
  · cases eq : q.assertions.isEmpty with
    | true => rw [eq] at ne;contradiction
    | false => rfl
  · intro x hx
    exact eq_of_beq (TemporalBoundary.each unitsOK x hx)
  · split at good
    · contradiction
    · next st work => exact ⟨st,work,TemporalBoundary.each good⟩

end JsProof.Test262.TemporalWrap
