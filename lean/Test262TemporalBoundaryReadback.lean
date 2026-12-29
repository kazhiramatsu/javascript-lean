import Test262TemporalBoundaryNested

/-!
Assignments to the inner loop variable and either while cursor
must leave the current outer binding intact. Relate the turn trace to
the reads of duration and start in every execution of the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

def Holds (strict : Bool) (e : Env) (k : Key) (i : ObjectId) :=
  e.read (.script strict) k = some (.object i)

variable {e f g : Env} {strict : Bool} {k : Key}

theorem transfer (a : g.locals = e.locals) (b : g.target.own k = e.target.own k)
    (h : Holds strict e k i) : Holds strict g k i := by
  unfold Holds Env.read at h ⊢
  rw [a,b]
  exact h

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {pr : Program} {xs : List (Entry Start)} {ds : List (Entry Amount)}
  {span : Entry Amount} {n : Nat}

def BoundPair (strict : Bool) (r : Host) (pr : Program) (span : Entry Amount) :
    Action Start S :=
  fun x e w c g u a => Holds strict e (key "duration") span.id ∧
    Holds strict e (key "start") x.id ∧ runDate strict r pr span x e w c g u a ∧
    Holds strict g (key "duration") span.id ∧ Holds strict g (key "start") x.id

def BoundRow (strict : Bool) (r : Host) (pr : Program) (j : ObjectId)
    (xs : List (Entry Start)) : Action Amount S :=
  fun d => ForOf strict r j (key "start") (BoundPair strict r pr d) xs

theorem reads (trace : Turns strict r j (key "start") (runDate strict r pr span)
    n xs e w c g u a) (initial : Holds strict e (key "duration") span.id) :
    Turns strict r j (key "start") (BoundPair strict r pr span) n xs e w c g u a := by
  induction trace with
  | endOf stop => exact .endOf stop
  | more receipt assign act _ ih =>
    have atBegin := transfer assign.locals (assign.other (key "duration") (by decide)) initial
    obtain ⟨v,made,cycle⟩ := act
    have atEnd := transfer cycle.locals
      (cycle.other (key "duration") (by decide) (by decide)) atBegin
    refine .more receipt assign ⟨atBegin,assign.read,?_,atEnd,?_⟩ (ih atEnd)
    · exact ⟨v,made,cycle⟩
    · exact transfer cycle.locals (cycle.other (key "start") (by decide) (by decide)) assign.read

theorem both (trace : Turns strict r i (key "duration") (runDuration strict r pr j xs)
    n ds e w c g u a) :
    Turns strict r i (key "duration") (BoundRow strict r pr j xs) n ds e w c g u a := by
  induction trace with
  | endOf stop => exact .endOf stop
  | more receipt assign act _ ih =>
    obtain ⟨t,op,steps⟩ := act
    exact .more receipt assign ⟨t,op,reads steps assign.read⟩ ih

theorem everyRead (trace : execute strict r pr ds xs i j e w c g u a) :
    ForOf strict r i (key "duration") (BoundRow strict r pr j xs) ds e w c g u a := by
  obtain ⟨t,op,steps⟩ := trace
  exact ⟨t,op,both steps⟩

end JsProof.Test262.TemporalBoundary
