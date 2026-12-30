import Test262TemporalOverflowReadDispatch

/-!
The original script reuses both the proxy and log after clearing it. The number branch works for every options continuation. The two other calls have exactly the same observable reads and different completions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)
open TemporalTypes (TypeErrorInfo Global Fault Caught Clean Stored)
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i d a : ObjectId}
variable {f : Family} {s : Text} {b : Bag} {p : Program} {x : Series} {v : ISO.Reading}
variable {keys : List Field} {events : List Event} {opt : Setup}

structure Sequence (x : Series) (v : ISO.Reading) (events : List Event) : Prop where
  first : invoke x.family (.string x.text) (options x.bag x.family) =
    some (.result v.payload,events)
  compare : TemporalObserved.agrees (events.map Event.label) x.expected = true
  spliceFirst : Reset events
  second : ∀ k, invoke x.family (.number x.primitive) k = some (.error .type,[])
  spliceSecond : Reset []
  third : invoke x.family (.object x.record) (options x.bag x.family) =
    some (.error .range,events)
  compareAgain : TemporalObserved.agrees (events.map Event.label) x.expected = true

theorem Accepted.sequence (ok : Accepted x v events) : Sequence x v events := by
  have eq := TemporalObserved.agrees_iff.mpr ok.compare
  refine ⟨?_,eq,ok.reads.reset,?_,empty_reset,?_,eq⟩
  · rw [invoke,decode,ok.parsed.run]
    exact ok.reads.run (fun _ => .result v.payload)
  · intro k
    rw [invoke,ok.contradiction.form]
    rfl
  · rw [invoke,ok.contradiction.scanned]
    change options _ _ _ = _
    rw [ok.reads.run,after,ok.contradiction.reject]

def site (f : Family) : Site := ⟨f,.fromString⟩

def Program.family : Program → Family
  | .malformed _ f _ => f
  | .calls series => series.family

def check (p : Program) :=
  (site p.family).target.admitted &&
    match p with
    | .malformed _ f s => failed f s
    | .calls series => approved series

structure Context (r : Realm) (e : TypeErrorInfo) (f : Family) (w : World S) : Prop where
  global : Global r e (site f) w
  clean : Clean r w

theorem Context.keep (ctx : Context r e f w) (later : w.extendsHeap t) :
    Context r e f t := ⟨ctx.global.preserved later,ctx.clean.preserved later⟩

open TemporalInvalid.Example in
theorem possible (f : Family) : ∃ r e, ∃ w : World Unit, Context r e f w := by
  let s := site f
  obtain ⟨_,node,_,pres⟩ := World.push_state (world s) (box "constructor" 9) none
  obtain ⟨_,_,_,later⟩ := World.push_state ((world s).push (box "constructor" 9) none) {} none
  refine ⟨realm,⟨8,9⟩,_,⟨(live s).preserved (World.append pres later),?_,by decide⟩,?_⟩
  · exact ⟨_,(later.2 _ _ node).1,Object.own_put _ _ _⟩
  · exact ⟨{},rfl,rfl,fun _ => rfl⟩

end JsProof.Test262.TemporalOverflowRead
