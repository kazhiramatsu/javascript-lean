import Test262TemporalSeriesRead

/-!
Each iteration uses one receiver for its entire body. An optional
second call uses the original receiver and the explicit reject option.
A block-scoped construction can be collected only after both calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalSeries
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str)
open TopLevel (Env)
open TemporalMerge (Params Calendars Live At Ready put)
open TemporalDay (Statement State Dates Trial Step Host Extension same)

def Row.number (x : Row) : V := .primitive (.number (.ofNat x.month))
def Row.text (x : Row) : V := str x.code.text

def Loop.accept (l : Loop) (p : Params) (x : Row) (v : DateValue) :=
  (l.first x).check p v && (!l.paired || (l.second x).check p v)

def Loop.good (l : Loop) (p : Params) (d : Dates) (x : Row) :=
  match l.mode with
  | .each =>
    match d (key l.id) with
    | none => false
    | some v => l.accept p x v
  | .codes y a _ =>
    match createDate p.system p.kind (Loop.localDate y a x) with
    | none => false
    | some v =>
      TemporalDay.unique [key "monthCode",key l.id] &&
        decide (x.convert = some (Values.Number.ofNat x.month)) && l.accept p x v

inductive Finish (r : Host) (p : Params) (l : Loop) (x : Row)
    (v : DateValue) (i opt : ObjectId) (w : World S) (store : Calendars) :
    World S → Calendars → Prop where
  | once (stop : l.paired = false) : Finish r p l x v i opt w store w store
  | again (more : l.paired = true) (call : Step r p v i opt w store (l.second x) t later) :
    Finish r p l x v i opt w store t later

def Calls (strict : Bool) (r : Host) (p : Params) (l : Loop) (x : Row) (opt : ObjectId)
    (e localEnv : Env) (w : World S) (store : Calendars) (t : World S) (later : Calendars) :=
  ∃ i v a next, localEnv.read (.script strict) (key l.id) = some (.object i) ∧
    e.read (.script strict) (key "options") = some (.object opt) ∧
    Step r p v i opt w store (l.first x) a next ∧ Finish r p l x v i opt a next t later

variable {S : Type} {p : Params} {w : World S} {r : Host} {e f : Env} {d : Dates}
  {store : Calendars} {i opt : ObjectId} {v : DateValue} {x : Row} {l : Loop}

theorem calls (strict : Bool) (ready : State r p opt d e w store)
    (receiver : At r p v w store i) (access : TemporalDay.bound f (key l.id) (.object i))
    (ok : l.accept p x v) :
    ∃ t later, Calls strict r p l x opt e f w store t later ∧ Extension w store t later := by
  obtain ⟨hit,next⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,mid,first⟩ := TemporalDay.step (id := i) (opt := opt) ⟨ready.live,receiver,ready.policy⟩ hit
  cases h : l.paired with
  | false =>
    exact ⟨a,mid,⟨i,v,a,mid,(access.read _).1,(ready.options.read _).1,first,.once h⟩,first.kept⟩
  | true =>
    simp only [h,Bool.not_true,Bool.false_or] at next
    have moved := ready.extend first.kept
    obtain ⟨t,later,second⟩ := TemporalDay.step (id := i) (opt := opt)
      ⟨moved.live,first.kept.slots receiver,moved.policy⟩ next
    exact ⟨t,later,⟨i,v,a,mid,(access.read _).1,(ready.options.read _).1,first,.again h second⟩,
      first.kept.trans second.kept⟩

end JsProof.Test262.TemporalSeries
