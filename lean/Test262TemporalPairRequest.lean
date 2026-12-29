import Test262TemporalPairCalendar

/-!
For weeks a fresh options object is allocated before method entry.
The reads occur after converting the other argument. A call with no
second argument uses the empty lookup and allocates no observable bag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalDistance (request settings Checked checked)
open Difference (defaultUnit granularity)

def weekName := ascii "weeks"

def rest (w : World S) (week : Bool) : List V :=
  if week then [.object w.heap.nodes.length] else []

def prepare (r : Host) (w : World S) (week : Bool) : World S :=
  if week then w.push (request.bag r.base weekName) none else w

def Missing (k : CalendarYear.Kind) :=
  ∃ steps, Options.readOrder .difference k.family = some steps ∧
    steps.all (fun s => decide (s.check .difference (fun _ => none) = .next)) = true ∧
    defaultUnit k = (if k = .zoned then .hour else .day)

def Request (r : Host) (w : World S) (week : Bool) :=
  if week then w.heap.node w.heap.nodes.length = none ∧
    (prepare r w true).heap.node w.heap.nodes.length = some (request.bag r.base weekName) ∧
    (prepare r w true).internal w.heap.nodes.length = none
  else prepare r w false = w ∧ rest w false = []

def Accepted (k : CalendarYear.Kind) (w t : World S) (week : Bool) :=
  if week then Checked t w.heap.nodes.length k.family weekName (granularity k true)
  else Missing k

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}

theorem weeks (k : CalendarYear.Kind) (kind : k ≠ .yearMonth) :
    settings k.family weekName = some (granularity k true) := by
  cases k <;> first | contradiction | rfl

theorem missing (k : CalendarYear.Kind) (kind : k ≠ .yearMonth) : Missing k := by
  cases k <;> first | contradiction | exact ⟨_,rfl,rfl,rfl⟩

theorem requested {params : Params} (live : Live r params w) (kind : params.kind ≠ .yearMonth)
    (week : Bool) : Request r w week ∧ w.extendsHeap (prepare r w week) ∧
      ∀ t, (prepare r w week).extendsHeap t → Accepted params.kind w t week := by
  cases week with
  | false => exact ⟨⟨rfl,rfl⟩,World.unchanged w,fun _ _ => missing params.kind kind⟩
  | true =>
    obtain ⟨new,node,blank,keep⟩ := World.push_state w (request.bag r.base weekName) none
    refine ⟨⟨new,node,blank⟩,keep,?_⟩
    intro t ex
    exact checked (r := r) (live.clean.preserved (World.append keep ex))
      (ex.2 _ _ node).1 (weeks params.kind kind)

end JsProof.Test262.TemporalPair
