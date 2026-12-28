import Test262TemporalStringOptionProvided

/-!
The helper first evaluates its argument. Inside the callback the
callee is retrieved before the options literal is allocated, with
the same receiver preserved through the branded method entry.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalRound (Point Converted Held Created)
open TemporalTypes (Global TypeErrorInfo)
open Rounding (Mode)

variable {p : Program} {a b : Point} {arg : Option Point} {m : Mode} {u : Text}
  {S : Type} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId} {w t v z : World S}
  {strict : Bool} {s : Sample}

variable {args : List V}

structure Entry (strict : Bool) (r : Realm) (p : Program) (a : Point) (arg : Option Point)
    (i : ObjectId) (args : List V) (s : Sample) (w z : World S) : Prop where
  callback : ∃ x t actual u j v, Supplied r w s x t ∧
    Bound r t p a arg i args ∧
    TemporalBuiltin.Resolved strict t.heap r.root r.fn p.site.target ∧
    r.calls r.fn = true ∧ TemporalInvalid.MemberLookup r p.site t i ∧
    Provided r t p.input.family p.test.literal actual u ∧
    j = u.heap.nodes.length ∧ u.heap.node j = none ∧
    v = u.push (config r p.bag x) none ∧ v.internal j = none ∧
    TemporalInvalid.Enters p.site v i (args ++ actual ++ [.object j]) ∧
    v.internal i = some a.payload ∧ Operand r v arg z ∧
    Visible z j p.bag x ∧
    (∀ call, Get call z.heap j (key p.bag.field) (.object j) 2 (.normal x,z.heap))

theorem enter (strict : Bool) (g : Global r e p.site w) (clean : Clear r w)
    (ctx : Bound r w p a arg i args) (s : Sample) :
    ∃ z, Entry strict r p a arg i args s w z ∧ w.extendsHeap z := by
  obtain ⟨x,t,init,wt⟩ := supply r w s
  have before := ctx.later wt
  have live := (g.preserved wt).site
  have lookup := Ready.method before.ready live (member p)
  obtain ⟨actual,u,sent,tu⟩ := provide (clean.preserved wt) before.admitted
  obtain ⟨fresh,node,slot,uv⟩ := World.push_state u (config r p.bag x) none
  have tv := World.append tu uv
  have env := before.later tv
  have accepted := TemporalInvalid.enters env.ready (args ++ actual ++ [.object u.heap.nodes.length])
  obtain ⟨z,copy,vz⟩ := operand env.other
  have wz := World.append wt (World.append tv vz)
  have reads := visible (clean.options.preserved wz) (vz.2 _ _ node).1
  exact ⟨z,⟨x,t,actual,u,_,_,init,before,live.resolved strict,live.callable,lookup,sent,rfl,fresh,
    rfl,slot,accepted,env.self.slot,copy,reads,suppliedValue reads⟩,wz⟩

def exception : CoerceOption.Error → TemporalTypes.Fault
  | .type => .type
  | .range => .range

structure Throws (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (a : Point)
    (arg : Option Point) (i : ObjectId) (args : List V) (s : Sample) (w t : World S) : Prop where
  body : ∃ z, Entry strict r p a arg i args s w z ∧
    CoerceOption.Failed p.plan p.bag p.reply s ∧
    TemporalTypes.Caught r e z t (exception (fault s))

theorem throws (strict : Bool) (g : Global r e p.site w) (clean : Clear r w)
    (ctx : Bound r w p a arg i args) (ok : CoerceOption.Valid p.plan p.input.family p.bag p.reply)
    (mem : s ∈ negatives) :
    ∃ t, Throws strict r e p a arg i args s w t ∧ w.extendsHeap t := by
  obtain ⟨z,call,wz⟩ := enter strict g clean ctx s
  obtain ⟨t,caught,zt⟩ := TemporalTypes.caught (g.preserved wz) (exception (fault s))
  exact ⟨t,⟨z,call,CoerceOption.failed ok mem,caught⟩,World.append wz zt⟩

end JsProof.Test262.TemporalStringOption
