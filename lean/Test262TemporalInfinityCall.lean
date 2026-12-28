import Test262TemporalInfinityArguments

/-!
Cut off all later conversions and option reads at ToIntegerWithTruncation.
Both signs of infinity jump directly to the range exception. The
continuation ranges over the rest of the operation, including options.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId} {k : Part} {xs : Bag}
  {v : V} {ks : List Part}
  {p : Program} {j : ObjectId} {sym : SymbolId} {u : World S} {sign : Sign}
  {a : Trial} {opt : Option Text} {strict : Bool}

def gate (r : Realm) (w : World S) (n : Number)
    (rest : Number → World S → Objects.Completion V × World S) :=
  if n.finiteUnits.isSome then rest n w else TemporalInvalid.raiseRange r w

structure Call (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program)
    (i j : ObjectId) (k : Part) (sign : Sign) (opt : Option Text) (a : Trial)
    (w u z y d t : World S) (v : V) (b : ObjectId) (more : List V) (log : NumberHook.Log) : Prop where
  probe : Probe r sym k sign w a.observed v u
  resolves : TemporalBuiltin.Resolved strict u.heap r.root r.fn p.site.target
  callable : r.calls r.fn = true
  member : p.site.op.proto = true → TemporalInvalid.MemberLookup r p.site u i
  evaluates : Argument r p j k v u opt b more z
  enters : p.site.op.proto = true → TemporalInvalid.Enters p.site z i (arguments p i b a more)
  first : Prior r p i a z y
  reads : Fetch y b p.values k v p.order
  number : Convert sym k sign y v d log
  abrupt : ∀ rest, gate r d sign.number rest = TemporalInvalid.raiseRange r d
  caught : TemporalInvalid.Caught r d t

def Attempt (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program)
    (i j : ObjectId) (k : Part) (sign : Sign) (opt : Option Text) (a : Trial) (w t : World S) :=
  ∃ u z y d v b more, Call strict r sym p i j k sign opt a w u z y d t v b more
    (expected k a.observed)

theorem attempt (strict : Bool) (h : Context r sym p i j w) (ok : Checked p)
    (sign : Sign) (key : k ∈ p.keys) (opt : Option Text) (member : a ∈ trials p.site) :
    ∃ t, Attempt strict r sym p i j k sign opt a w t ∧ w.extendsHeap t := by
  obtain ⟨v,u,init,wu⟩ := probe k sign h.base a.observed
  have ctx := h.preserved wu
  obtain ⟨b,more,z,args,uz⟩ := argument ctx k v opt
  obtain ⟨y,first,zy⟩ := prior (ctx.preserved uz) ok member
  have uy := World.append uz zy
  have reads := fetch (args.holds.preserved zy) (ctx.clean.preserved uy) (ok.all k key)
  obtain ⟨d,num,yd⟩ := convert init uy
  have ud := World.append uy yd
  obtain ⟨t,caught,dt⟩ := TemporalInvalid.caught (ctx.live.preserved ud)
  refine ⟨t,⟨u,z,y,d,v,b,more,init,ctx.live.resolved strict,ctx.live.callable,
    fun proto => (ctx.member ok proto).method ctx.live proto,args,
    fun proto => TemporalInvalid.enters ((ctx.member ok proto).preserved uz) _,
    first,reads,num,?_,caught⟩,World.append wu (World.append ud dt)⟩
  intro rest
  rw [gate,sign.notFinite]
  rfl

end JsProof.Test262.TemporalInfinity
