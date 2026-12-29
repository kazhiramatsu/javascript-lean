import Test262TemporalBoundaryGetter
import Test262TemporalChainVars

/-!
The initial var write and every loop iteration store the new receiver
before evaluating the guard. An iteration may continue only on a
non-first day. The last value remains in the Script variable.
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

def variables : List Key :=
  [key "duration",key "start",key "endYesterdayNextDay",key "startReverseNextDay"]

def cursor (back : Bool) :=
  if back then key "startReverseNextDay" else key "endYesterdayNextDay"

theorem member (back : Bool) : cursor back ∈ variables := by cases back <;> decide

inductive Advances (strict : Bool) (r : Host) (p : Params) (sub back : Bool) :
    ObjectId → DateValue → Env → World S → Calendars →
    ObjectId → DateValue → Env → World S → Calendars → Prop where
  | stop (op : Invoke r p sub i v (.literal sub true) w c j z t b)
      (assigned : Write strict e (cursor back) (.object j) f)
      (guard : ReadDay r p j z t) (first : z.place.day = 1) :
      Advances strict r p sub back i v e w c j z f t b
  | next (op : Invoke r p sub i v (.literal sub true) w c j z t b)
      (assigned : Write strict e (cursor back) (.object j) f)
      (guard : ReadDay r p j z t) (again : z.place.day ≠ 1)
      (more : Advances strict r p sub back j z f t b l out g u a) :
      Advances strict r p sub back i v e w c l out g u a

structure Progress (strict : Bool) (r : Host) (p : Params) (sub back : Bool)
    (i : ObjectId) (v : DateValue) (e : Env) (w : World S) (c : Calendars)
    (j : ObjectId) (out : DateValue) (g : Env) (u : World S) (a : Calendars) : Prop where
  trace : Advances strict r p sub back i v e w c j out g u a
  slot : At r.host p out u a j
  kept : Extension w c u a
  vars : Vars variables g
  read : g.read (.script strict) (cursor back) = some (.object j)
  locals : g.locals = e.locals
  other : ∀ q, q ≠ cursor back → g.target.own q = e.target.own q

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}

theorem progress (strict back : Bool) (date : p.kind ≠ .yearMonth) (path : Walk p sub v out)
    {e : Env} (vars : Vars variables e) (live : Live r p w) (slot : At r.host p v w c i) :
    ∃ j g u a, Progress strict r p sub back i v e w c j out g u a := by
  induction path generalizing e i w c with
  | last step first =>
    obtain ⟨j,u,a,h⟩ := invoke live slot (src := .literal sub true) trivial step
    obtain ⟨f,assign,next⟩ := TemporalChain.write strict (.object j) vars (member back)
    have read := readDay date (live.keep h.preserved.kept) h.slot step.kept
    exact ⟨j,f,u,a,.stop h assign read first,h.slot,h.preserved,next,assign.read,
      assign.locals,assign.other⟩
  | another step again _ ih =>
    obtain ⟨j,t,b,h⟩ := invoke live slot (src := .literal sub true) trivial step
    obtain ⟨f,assign,next⟩ := TemporalChain.write strict (.object j) vars (member back)
    have active := live.keep h.preserved.kept
    have read := readDay date active h.slot step.kept
    obtain ⟨l,g,u,a,more⟩ := ih next active h.slot
    exact ⟨l,g,u,a,.next h assign read again more.trace,more.slot,h.preserved.trans more.kept,
      more.vars,more.read,more.locals.trans assign.locals,fun q ne =>
        (more.other q ne).trans (assign.other q ne)⟩

end JsProof.Test262.TemporalBoundary
