import Test262TemporalConstructorInfinityLink

/-!
The original constructor resolves through the Temporal namespace. A conversion failure allocates a fresh exception whose constructor is read through the realm's RangeError prototype. All earlier allocations are preserved.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}
variable {v : V} {vs : List V} {mon : Bool} {log : Log} {k : Nat}

def site (f : Family) : Site := ⟨f,.fromString⟩

structure Context (r : Realm) (sym : SymbolId) (f : Family) (w : World S) : Prop where
  live : Live r (site f) w
  callable : r.calls r.ctor = true
  base : Base w r.objectProto sym

theorem Context.keep (ctx : Context r sym f w) (e : w.extendsHeap t) :
    Context r sym f t := ⟨ctx.live.preserved e,ctx.callable,ctx.base.preserved e⟩

open TemporalInvalid.Example in
theorem example_ctx (f : Family) : ∃ r sym, ∃ w : World Unit, Context r sym f w :=
  ⟨realm,0,world (site f),live _,rfl,⟨{},rfl,rfl,rfl⟩⟩

structure Call (strict : Bool) (r : Realm) (sym : SymbolId) (f : Family) (monitor : Bool)
    (as : List Arg) (expected : List Text) (w t : World S) : Prop where
  resolve : TemporalBuiltin.Resolved strict w.heap r.root r.ctor (target f)
  callable : r.calls r.ctor = true
  arity : minimum f ≤ as.length ∧ as.length ≤ width f
  exact : as.all Arg.exact = true
  prepare : ∃ vs u z es, MakeAll r.objectProto sym w as vs u ∧ Usable sym u as vs ∧
    (monitor = true → Spread (cal f) as.length ∧ Relates (cal f) 0 as (output (cal f) as.length) vs) ∧
    Prefix as es ∧ Attempt r sym u [] as vs z es ∧
    TemporalInvalid.Caught r z t ∧ labels es = expected ∧ w.extendsHeap u ∧ u.extendsHeap z
  kept : w.extendsHeap t

theorem call {expected} (strict : Bool) (ctx : Context r sym f w)
    (ok : Accepted f mon xs expected) : ∃ t, Call strict r sym f mon xs expected w t := by
  obtain ⟨vs,u,alloc,ready,wu⟩ := makeAll ctx.base xs
  obtain ⟨es,pre,eq⟩ := ok.outcome
  obtain ⟨z,steps,uz⟩ := attempt r ready ok.exact pre []
  have wz := World.append wu uz
  obtain ⟨t,err,zt⟩ := TemporalInvalid.caught (ctx.keep wz).live
  refine ⟨t,TemporalBuiltin.resolved strict (.ctor ctx.live.first),ctx.callable,
    ⟨ok.layout.1,ok.layout.2.1⟩,ok.exact,
    ⟨vs,u,z,es,alloc,ready,?_,pre,steps,err,eq,wu,uz⟩,World.append wz zt⟩
  intro h
  subst mon
  exact linked ok ready

end JsProof.Test262.TemporalConstructorInfinity
