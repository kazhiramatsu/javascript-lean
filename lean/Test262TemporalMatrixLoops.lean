import Test262TemporalMatrixBody

/-!
Each iteration gets its own immutable cells. The two nested loops
share effects on the heap and calendar slots but no loop variables
leak into a later iteration or the enclosing Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalBoundary (Block block)

def Inner (strict : Bool) (r : Host) (c : Context) (s : Slot) (target : Object)
    (e : Env) (msg : Message) : Body (Entry Case) S :=
  fun y w a t b => ∃ m f text,
    Pattern r y.id (y.item.values c) w m ∧ Block strict target (y.item.bindings c) f ∧
    Called strict r c s e f m a y.item msg text t b

def Outer (strict : Bool) (r : Host) (c : Context) (target : Object) (msg : Message) :
    Body (Entry Slot) S :=
  fun y w a t b => ∃ j m e,
    Split r y.id y.item.front (y.item.units.map Entry.cell) w j m ∧
    Block strict target (y.item.bindings j) e ∧
    e.read (.script strict) (key "units") = some (.object j) ∧
    Loop r j Entry.cell (Inner strict r c y.item target e msg) y.item.units m a t b

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Case} {q : Row}
  {strict : Bool} {p : Program}
variable {s : Slot} {msg : Message} {target : Object} {ys : List (Entry Slot)}

theorem inner (outer : Block strict target (s.bindings j) e)
    (ready : Ready r c.p w) (src : Source r c s w a)
    (held : ∀ x ∈ s.units, Held r c s.first s.second x w) :
    Closed (Inner strict r c s target e msg) s.units w a := by
  intro y mem start slots before
  have present := held y mem
  have current := ready.keep before.kept
  obtain ⟨u,pattern,ex⟩ := pattern current (present.table.keep before.kept)
  obtain ⟨f,localBlock⟩ := block strict target (y.item.names c)
  have more := same ex slots
  obtain ⟨text,t,b,step,keep⟩ := called outer localBlock (current.live.keep ex)
    (src.keep (before.trans more)) present.good msg
  exact ⟨t,b,⟨u,f,text,pattern,localBlock,step⟩,more.trans keep⟩

theorem outer (strict : Bool) (target : Object) (msg : Message)
    (ready : Ready r c.p w) (seen : ∀ y ∈ ys, Stored r c a y w) :
    Closed (Outer strict r c target msg) ys w a := by
  intro y mem start slots before
  have row := (seen y mem).keep before
  have current := ready.keep before.kept
  obtain ⟨j,u,split,table,ex⟩ := splitRow (front := y.item.front)
    (rest := y.item.units.map Entry.cell) current row.table
  obtain ⟨e,block⟩ := block strict target (y.item.names j)
  have read := (block.read (key "units") (.object j) (.tail _ (.tail _ (.tail _ (.head _))))).1
  have next := current.keep ex
  have more := same ex slots
  have stable := row.keep more
  obtain ⟨t,b,steps,keep⟩ := loop next (inner (msg := msg) block next stable.source stable.parts) table
  exact ⟨t,b,⟨j,u,e,split,block,read,steps⟩,more.trans keep⟩

end JsProof.Test262.TemporalMatrix
