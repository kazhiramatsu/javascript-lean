import Test262TemporalBoundaryBlock

/-!
The two legs share the very same duration and start date. The return
trip uses the computed terminal object, not a newly constructed copy
of the comparison fields. Both loop variables retain their inputs.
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

structure Cycle (strict : Bool) (r : Host) (p : Params) (sub : Bool)
    (i : ObjectId) (v : DateValue) (id : ObjectId) (d : Amount)
    (e : Env) (w : World S) (c : Calendars) (g : Env) (u : World S) (a : Calendars) : Prop where
  trace : ∃ j z t b x y l h f mid base m n k out localEnv,
    Invoke r p sub i v (.span id d false) w c j z t b ∧
    Journey strict r p sub false i v (.span id d false) j z e t b x y l h f mid base ∧
    Journey strict r p sub true l h (.span id d true) i v f mid base m n k out g u a ∧
    Block strict e.target (constants j x y m n) localEnv
  start : At r.host p v u a i
  duration : Span r d u id
  kept : Extension w c u a
  vars : Vars variables g
  locals : g.locals = e.locals
  other : ∀ q, q ≠ cursor false → q ≠ cursor true → g.target.own q = e.target.own q

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {e : Env}

theorem cycle (strict : Bool) (date : p.kind ≠ .yearMonth)
    (vars : Vars variables e) (live : Live r p w) (slot : At r.host p v w c i)
    (span : Span r d w id) (proved : RoundTrip p sub v d) :
    ∃ g u a, Cycle strict r p sub i v id d e w c g u a := by
  obtain ⟨z,h,out,call,first,second⟩ := proved.calls
  obtain ⟨j,t,b,op⟩ := invoke live slot (src := .span id d false) span call
  obtain ⟨x,y,l,f,mid,base,go⟩ := journey strict false date vars (live.keep op.preserved.kept)
    (op.preserved.slots slot) (src := .span id d false) (span.keep op.preserved.kept) op.slot first
  have next := op.preserved.trans go.kept
  obtain ⟨m,n,k,g,u,a,back⟩ := journey strict true date go.vars (live.keep next.kept)
    go.assertion.actual (src := .span id d true) (span.keep next.kept) (next.slots slot) second
  have keep := next.trans back.kept
  obtain ⟨localEnv,block⟩ := body strict e.target j x y m n
  exact ⟨g,u,a,⟨j,z,t,b,x,y,l,h,f,mid,base,m,n,k,out,localEnv,op,go,back,block⟩,
    keep.slots slot,span.keep keep.kept,keep,back.vars,back.locals.trans go.locals,
    fun q a b => (back.other q b).trans (go.other q a)⟩

end JsProof.Test262.TemporalBoundary
