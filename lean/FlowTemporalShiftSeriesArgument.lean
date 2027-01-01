import FlowTemporalShiftSeriesCreate

/-!
Resolve branded objects, text and plain fields separately. The bag address
comes from the allocation frontier before the first field read. Conversion
copies the duration and allocates a second, signed copy only for subtract.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeriesComposition
open Objects Objects.Temporal TemporalShiftSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make fresh lookup Env reserve)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
  {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
  {b : Base} {arg : Operand} {q : Query} {p : TemporalShiftSeries.Program} {xs : Bag} {text : Text}
  {m : Host} {loc : Locations} {name : String} {val : V} {sys : Machine S}

open TemporalTypesComposition (durationValue duration_iff)

def argumentPlan (strict : Bool) (m : Host) (e : Env) (loc : Locations) :
    Operand → Code S (V × Duration)
  | .object b => (resolveBase strict m e loc b).bind fun pair =>
    match pair.1 with
    | .duration d => .done (.object pair.2,d)
    | _ => .blocked "expected a duration operand"
  | .span raw => (pick (span raw)).bind fun d => .done (.primitive (.text raw),d)
  | .record xs => .read fun w =>
      (amount m xs).bind fun d => .done (.object w.heap.nodes.length,d)

theorem argument_iff :
    Flow.Runs sys (argumentPlan strict m e loc arg) w (val,d) t ↔
      ArgumentStep strict m w e loc arg val d t := by
  constructor
  · intro h
    cases arg with
    | object b =>
      rw [argumentPlan,Flow.Runs.bind_iff] at h
      obtain ⟨⟨x,i⟩,_,receiver,done⟩ := h
      have read := base_iff.mp receiver
      cases x <;> cases done
      exact .branded read (base_state read).2
    | span text =>
      rw [argumentPlan,Flow.Runs.bind_iff] at h
      obtain ⟨_,_,read,done⟩ := h
      obtain ⟨hit,rfl⟩ := pick_iff.mp read
      cases done
      exact .text (span_iff.mp hit).1 (span_iff.mp hit).2
    | record xs =>
      rw [argumentPlan,Flow.Runs.read_iff,Flow.Runs.bind_iff] at h
      obtain ⟨_,_,read,done⟩ := h
      cases done
      obtain ⟨⟨j,made⟩,ok⟩ := amount_iff.mp read
      have eq := made.made.2.1
      subst j
      exact .ordinary made ok
  · intro h
    cases h with
    | branded read _ =>
      rw [argumentPlan,Flow.Runs.bind_iff]
      exact ⟨(_,_),_,base_iff.mpr read,.done⟩
    | text h valid =>
      rw [argumentPlan,Flow.Runs.bind_iff]
      exact ⟨_,_,pick_iff.mpr ⟨span_iff.mpr ⟨h,valid⟩,rfl⟩,.done⟩
    | ordinary made ok =>
      rw [argumentPlan,Flow.Runs.read_iff,Flow.Runs.bind_iff,made.made.2.1]
      exact ⟨_,_,amount_iff.mpr ⟨⟨_,made⟩,ok⟩,.done⟩

theorem argument_state (h : ArgumentStep strict m w e loc arg val d t) : w.extendsHeap t := by
  cases h with
  | branded read _ => exact (base_state read).1
  | text => exact World.unchanged _
  | ordinary made _ => exact made.extension

def signed (r : Realm) (sub : Bool) (d : Duration) : Code S Unit :=
  if sub then durationValue r (negateDuration d) else .done ()

theorem signed_iff :
    Flow.Runs sys (signed r sub d) w () t ↔ TemporalDefault.Signed r w d sub t := by
  cases sub with
  | true => exact duration_iff
  | false =>
    change Flow.Runs sys (.done ()) w () t ↔ t = w
    rw [Flow.Runs.done_iff,and_iff_right rfl,eq_comm]

def conversion (r : Realm) (sub : Bool) (d : Duration) : Code S Unit :=
  seq (durationValue r d) (signed r sub d)

theorem converted_iff :
    Flow.Runs sys (conversion r sub d) w () t ↔ Converted r sub w d t := by
  rw [conversion,seq_iff]
  constructor
  · rintro ⟨u,first,second⟩
    obtain ⟨i,created⟩ := duration_iff.mp first
    exact ⟨i,u,created,signed_iff.mp second⟩
  · rintro ⟨i,u,h,more⟩
    exact ⟨u,duration_iff.mpr ⟨i,h⟩,signed_iff.mpr more⟩

theorem conversion_preserves (ok : Converted r sub w d t) : w.extendsHeap t := by
  obtain ⟨i,u,first,second⟩ := ok
  have wu := first.state.2.2.2.2.2.2
  cases sub with
  | false =>
    have eq : t = u := second
    exact eq.symm ▸ wu
  | true =>
    obtain ⟨_,made⟩ := second
    exact World.append wu made.state.2.2.2.2.2.2

end JsProof.Test262.TemporalShiftSeriesComposition
