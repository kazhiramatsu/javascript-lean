import Test262TemporalPairCompare

/-!
Rows for PlainYearMonth end after the two largest units. Other rows
must also compare the two week durations and the two default durations.
The next iteration sees the extended heap and none of the local bindings.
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


open TemporalBoundary (Block block)
open TemporalMatrix (Pattern pattern Body Closed)

def Tail (strict : Bool) (r : Host) (c : Context) (s : Slot) (outer e : Env)
    (w : World S) (a : Calendars) (t : World S) (b : Calendars) :=
  if c.p.kind = .yearMonth then t = w ∧ b = a
  else ∃ i j f m l g u h last,
    Prepare strict r c s outer e w a i j f m l ∧
    Twice strict r c s outer i j true f m l g u h ∧
    Twice strict r c s outer i j false g u h last t b

def Iteration (strict : Bool) (r : Host) (c : Context) (target : Object) : Body (Entry Slot) S :=
  fun y w a t b => ∃ m e g u h,
    Pattern r y.id y.item.values w m ∧ Block strict target y.item.bindings e ∧
    Checks strict r c y.item target e m a g u h ∧ Tail strict r c y.item e g u h t b

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}

theorem finish (outer : Block strict target s.bindings e) (full : Full r c.p t)
    (src : Source r c s t b) (ok : safe c s.first s.second)
    (steps : Checks strict r c s target e w a g t b) :
    ∃ u l, Tail strict r c s e g t b u l ∧ Extension t b u l := by
  unfold Tail
  by_cases kind : c.p.kind = .yearMonth
  · refine ⟨t,b,?_,same (World.unchanged _) _⟩
    rw [ite_eq_left kind]
    exact ⟨rfl,rfl⟩
  obtain ⟨i,j,f,m,h,first,tm,both,pending⟩ := prepared outer full kind src (waiting kind steps)
  obtain ⟨k,z,d,weeks,mz,next,more⟩ := twice outer (full.keep tm.kept) kind
    (src.keep tm.extension) ok both true pending
  have tz := tm.trans mz
  obtain ⟨last,u,l,days,zu,_⟩ := twice (ks := []) outer (full.keep tz.kept) kind
    (src.keep tz.extension) ok next false (by rw [List.append_nil];exact more)
  refine ⟨u,l,?_,(tz.trans zu).extension⟩
  rw [ite_eq_right kind]
  exact ⟨i,j,f,m,h,k,z,d,last,first,weeks,days⟩

theorem closed {ys : List (Entry Slot)} (strict : Bool) (target : Object)
    (full : Full r c.p w) (seen : ∀ y ∈ ys, Stored r c a y w) :
    Closed (Iteration strict r c target) ys w a := by
  intro y mem start slots before
  have row := (seen y mem).keep before
  have current := full.keep before.kept
  obtain ⟨m,steps,ex⟩ := pattern current.ready row.table
  obtain ⟨e,bindings⟩ := block strict target y.item.names
  have plus := same ex slots
  obtain ⟨g,u,h,checked,more⟩ := checks bindings (current.ready.keep ex) (row.keep plus)
  have su := plus.trans more
  obtain ⟨t,b,last,ut⟩ := finish bindings (current.keep su.kept)
    (row.source.keep su) row.both.2.2 checked
  exact ⟨t,b,⟨m,e,g,u,h,steps,bindings,checked,last⟩,su.trans ut⟩

end JsProof.Test262.TemporalPair
