import Test262TypedSetEffectsRealm

/-!
A getter can observe earlier writes through a join call. The recorded
state is a genuine prefix of the final write trace even on exceptional
completion. The projection uses the selected Number::toString spelling
or exact base-ten BigInt digits and the default comma separator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)


open TypedSetGate (isBig)
open TypedSetGate.Id (first obj thrower valueOf)
open TypedSetStore (Edit Edits image)
open TypedSetGate.Read (create literal endOf)
open DataViews (History Encoding Admits)
open TypedSetStore (Applied)
open TypedStaticStore (record)
open TypedArrays (Capacity)

def decimal : Datum → Option Text
  | .number n => NumberText.render n
  | .big i => some (NumberText.signed (decide (i < 0)) (NumberText.digits i.natAbs))
  | _ => none

def joined : Column → Option Text
  | [] => some []
  | x::xs => do
    let first ← decimal x
    if xs.isEmpty then return first
    return first ++ [44] ++ (← joined xs)

def calls (xs : Column) : List Observation → Option Column
  | [] => some []
  | m::ms => do
    let s ← joined (image xs m.edits)
    return .number (.ofNat m.index) :: .text s :: (← calls xs ms)

def Observation.earlier (es : Edits) (m : Observation) :=
  decide (es.drop (es.length-m.edits.length) = m.edits)

theorem Observation.prefix {es : Edits} {m : Observation} (ok : m.earlier es = true) :
    ∃ later, es = later ++ m.edits := by
  have cut := of_decide_eq_true ok
  have same := (List.take_append_drop (es.length-m.edits.length) es).symm
  rw [cut] at same
  exact ⟨_,same⟩

theorem Observation.concrete {es : Edits} {m : Observation} {xs : Column}
    {w : Witness} {le : Bool} {last : History} (ok : m.earlier es = true)
    (done : Applied w le xs es last) :
    ∃ old, Applied w le xs m.edits old ∧ ∀ pick, Admits pick last → Admits pick old := by
  obtain ⟨later,rfl⟩ := m.prefix ok
  exact done.prefixes

def caught (z : End State) (kind : Bool) :=
  match kind,z.status,z.phase,z.heap.extra.data.error with
  | true,.typeError,.put _,none => true
  | false,.thrown (.object id),.get i,some (j,.getter k) =>
    decide (id = j ∧ i = k ∧ z.heap.node id = some TypedSetGate.errorObject)
  | false,.thrown (.object id),.put _,some (j,.conversion) =>
    decide (id = j ∧ z.heap.node id = some TypedSetGate.errorObject)
  | _,_,_,_ => false

abbrev Good (z : End State) :=
  z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.data.error = none

def answers (p : Program) (z : End State) : Bool :=
  let state := z.heap.extra
  let values := image p.initial state.edits
  match p.expect with
  | .raised type expected =>
    caught z type && decide (state.detached = false ∧ values = expected)
  | .cells expected =>
    decide (Good z ∧ state.detached = false ∧ values = expected)
  | .order expected log =>
    decide (Good z ∧ state.detached = false ∧ values = expected ∧
      calls p.initial state.data.observations = some log)
  | .later seen bytes off size =>
    decide (Good z ∧ state.detached = true ∧ state.data.beforeCut = some state.edits ∧
      state.data.after = true ∧ state.data.called = seen ∧ seen = true ∧
      bytes = 0 ∧ off = 0 ∧ size = 0)

structure Observed (p : Program) (z : End State) : Prop where
  clean : z.heap.extra.data.bad = false
  prior : ∀ m ∈ z.heap.extra.data.observations, m.earlier z.heap.extra.edits = true
  answer : answers p z = true

def acceptable (p : Program) (z : End State) :=
  !z.heap.extra.data.bad &&
    z.heap.extra.data.observations.all (Observation.earlier z.heap.extra.edits) &&
    answers p z

theorem observed {p : Program} {z : End State} (ok : acceptable p z = true) :
    Observed p z := by
  rw [acceptable,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1.1,(Values.checked_all _ _).mp ok.1.2,ok.2⟩

theorem Observed.later {p : Program} {z : End State} {seen : Bool} {bytes off size : Nat}
    (done : Observed p z) (claim : p.expect = .later seen bytes off size) :
    Good z ∧ z.heap.extra.detached = true ∧ z.heap.extra.data.beforeCut = some z.heap.extra.edits ∧
      z.heap.extra.data.after = true ∧ z.heap.extra.data.called = seen ∧ seen = true ∧
      bytes = 0 ∧ off = 0 ∧ size = 0 := by
  have ok := done.answer
  rw [answers,claim] at ok
  exact of_decide_eq_true ok
end JsProof.Test262.TypedSetEffects
