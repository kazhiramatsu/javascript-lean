import FlowTemporalMonthFactory

/-!
The month width comes from the supplied calendar and its ISO slot. The
observer checks the actual daysInMonth read and the brand before delivering
the Number. Message conversion uses the profile's string-hint operation
and may be projected for every property callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}


open TemporalYearComposition (get get_iff)
open Conversion.Exotic (fromObject fromObject_iff)

private def view (r : TemporalMonth.Realm) : TemporalYear.Realm :=
  ⟨r.base,r.getter,r.getter⟩

def normal (out : V) (operation : World S → Option (Outcome S V)) : Code S Unit :=
  .action (fun t => do
    let (.normal v,h) ← operation t | none
    if v = out then some ((),{t with heap := h}) else none) "month operation failed"

theorem normal_ok {operation : World S → Option (Outcome S V)}
    (ok : operation w = some (.normal v,w.heap)) :
    Trace (normal v operation) w () w := by
  rw [normal,trace_iff,Flow.Runs.action_iff,ok]
  change (if v = v then some ((),w) else none) = _
  exact ite_eq_left rfl

def brand (p : TemporalMonth.Program) (i : ObjectId) (out : V) : Code S Unit :=
  normal out fun t => enter t.slots (.require p.kind.family) (.object i) [] t.heap
      (fun _ _ h => some (.normal out,h))

theorem brand_ok (ok : enter w.slots (.require p.kind.family) (.object i) [] w.heap
    (fun _ _ h => some (.normal v,h)) = some (.normal v,w.heap)) :
    Trace (brand p i v) w () w := normal_ok (operation := fun t => enter t.slots (.require p.kind.family)
      (.object i) [] t.heap (fun _ _ h => some (.normal v,h))) ok

def actual (r : TemporalMonth.Realm) (p : TemporalMonth.Program)
    (i y m : Nat) : Code S V :=
  .read fun w =>
    seq (ensure (decide (w.internal i = some (p.atMonth y m)))) <|
      (pick (CalendarMonth.width (p.calendar.widths y) (m-1))).bind fun n =>
        seq (get (view r) i (key "daysInMonth") (indexValue n)) <|
          seq (brand p i (indexValue n)) (.done (indexValue n))

theorem actual_run (made : Construct strict r p y m n w i t)
    (got : ResultAt r p t i n) :
    Trace (actual r p i y m) t (indexValue n) t := by
  obtain ⟨_,_,_,_,_,created⟩ := made.allocation
  rw [actual,trace_iff,Flow.Runs.read_iff,test_step,decide_eq_true_eq,Flow.Runs.bind_iff]
  exact ⟨created.2.2.2.1,n,t,pick_iff.mpr ⟨made.first.width,rfl⟩,
    seq_iff.mpr ⟨t,get_iff.mpr ⟨got.1,rfl⟩,seq_iff.mpr ⟨_,trace_iff.mp (brand_ok got.2.1),.done⟩⟩⟩

def printDate (r : TemporalMonth.Realm) (p : TemporalMonth.Program)
    (i y m : Nat) (call : Calls S) : Code S Unit :=
  let out := p.message y m
  seq (brand p i out) (normal out fun t => fromObject (display r i out call) 1 t.heap i (some .string))

theorem print_run (msg : Message r p t i y m) (call : Calls S) :
    Trace (printDate r p i y m call) t () t := by
  let op : World S → Option (Outcome S V) := fun z =>
    fromObject (display r i (p.message y m) call) 1 z.heap i (some .string)
  have hit : op t = some (.normal (p.message y m),t.heap) := fromObject_iff.mpr (msg.2.2 call)
  exact trace_iff.mpr (seq_iff.mpr ⟨t,trace_iff.mp (brand_ok (p := p) (i := i) msg.2.1),
    trace_iff.mp (normal_ok (operation := op) hit)⟩)

end JsProof.Test262.TemporalMonthComposition
