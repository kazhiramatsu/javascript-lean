import Test262TemporalBoundaryCheck

/-!
The inner iterator is reopened at index zero for each duration.
Every lexical input is looked up in the tables built before iteration.
Extension preserves those original references across intervening work.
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

def runDate (strict : Bool) (r : Host) (pr : Program) (d : Entry Amount) : Action Start S :=
  fun x e w c g u a => ∃ v, createDate pr.params.system pr.params.kind x.raw.2.fields = some v ∧
    Cycle strict r pr.params pr.sub x.id v d.id d.raw.2 e w c g u a

def runDuration (strict : Bool) (r : Host) (pr : Program) (j : ObjectId)
    (xs : List (Entry Start)) : Action Amount S :=
  fun d => ForOf strict r j (key "start") (runDate strict r pr d) xs

def execute {S : Type} (strict : Bool) (r : Host) (pr : Program) (ds : List (Entry Amount))
    (xs : List (Entry Start)) (i j : ObjectId) :=
  ForOf (S:=S) strict r i (key "duration") (runDuration strict r pr j xs) ds

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {pr : Program} {ds : List (Entry Amount)} {xs : List (Entry Start)}
  {e : Env} {span : Entry Amount}

theorem runDateClosed (strict : Bool) (h : Tables r pr ds xs i j w c)
    (ok : Checked pr) (selected : span ∈ ds) :
    Closed (runDate strict r pr span) xs w c := by
  intro x mem e t b vars ex
  have cur := h.keep ex
  obtain ⟨v,made,slot⟩ := cur.origins x mem
  have trip := cur.pair ok selected mem v made
  obtain ⟨g,u,a,done⟩ := cycle strict ok.kind vars cur.live slot
    (id:=span.id) (cur.spans span selected) trip
  exact ⟨g,u,a,⟨v,made,done⟩,done.kept,done.locals,done.vars⟩

theorem runDurationClosed (strict : Bool) (h : Tables r pr ds xs i j w c) (ok : Checked pr) :
    Closed (runDuration strict r pr j xs) ds w c := by
  intro d hd e t b vars ex
  have cur := h.keep ex
  exact forOf strict (by decide : key "start" ∈ variables) (runDateClosed strict cur ok hd)
    cur.right cur.methods vars

theorem executed (strict : Bool) (h : Tables r pr ds xs i j w c)
    (ok : Checked pr) (vars : Vars variables e) :
    ∃ g u a, execute strict r pr ds xs i j e w c g u a ∧
      Continued e w c g u a ∧ Tables r pr ds xs i j u a := by
  obtain ⟨g,u,a,res,done⟩ := forOf strict (by decide : key "duration" ∈ variables)
    (runDurationClosed strict h ok) h.left h.methods vars
  exact ⟨g,u,a,res,done,h.keep done.kept⟩

end JsProof.Test262.TemporalBoundary
