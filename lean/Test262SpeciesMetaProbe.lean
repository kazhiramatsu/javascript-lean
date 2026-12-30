import Test262SpeciesMetaLookup
import ObjectGlobalFunction

/-! Model verifyProperty at two sites. The global well-known symbol
survives the write and deletion attempts. A configurable getter name
survives the write, then the deletion succeeds on that getter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.SpeciesMeta
open Objects
open Values (Text Datum)
open PrimitiveHome (key address)
open Symbols (Constant)
open IntrinsicOwn (Reads)

structure Expected where
  value : Option Datum
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Lean.ToExpr

def Expected.flags (f : Expected) (c : Bool) :=
  decide (f.writable = false ∧ f.enumerable = false ∧ f.configurable = c)

def constant (f : Expected) :=
  knows initial && sees initial root (key "undefined") .undef &&
    f.flags false && decide (f.value = none)

structure Static (f : Expected) : Prop where
  resolved : Knows initial
  absent : Reads initial root (key "undefined") .undef
  constructor : Objects.Value.object symbol ≠ .undef
  species : Objects.Value.symbol Constant.species.id ≠ .undef
  actual : (Symbols.constructor .current).own (key "species") =
    some (.data (.symbol Constant.species.id) f.writable f.enumerable f.configurable)
  omitted : f.value = none
  probe : ∀ call, Constants.FrozenProbe call initial symbol (key "species")
    (.symbol Constant.species.id) trial

theorem observed (ok : constant f = true) : Static f := by
  obtain ⟨rest,omitted⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨reads,flags⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨found,absent⟩ := Bool.and_eq_true_iff.mp reads
  obtain ⟨w,e,c⟩ := of_decide_eq_true flags
  refine ⟨known found,seen absent,by decide,by decide,?_,of_decide_eq_true omitted,
    fun call => Constants.frozen_probe call primitive.1 primitive.2 (by decide)⟩
  rw [w,e,c]
  exact primitive.2

def probe (name : String) (s : Site) (f : Expected) : Option World := do
  let h ← GlobalVar.introduce root initial (key name)
  let (j,t) ← query h s
  let u ← GlobalVar.place root t (key name) (.object j)
  guard (sees u j IntrinsicOwn.Part.getter.key (.object s.getter))
  guard (decide (u.node s.getter = some s.fn))
  guard (f.flags true && decide (f.value = some (.text (Assignments.ascii s.title))))
  return u

structure Probed (name : String) (s : Site) (f : Expected) (u : World) : Prop where
  prepared : ∃ h j t,
    (∀ strict, GlobalVar.Introduced root strict initial (key name) h) ∧ Queried h s j t ∧
    (∀ call strict, GlobalVar.Placed root call strict t (key name) (.object j) u) ∧
    Reads u j IntrinsicOwn.Part.getter.key (.object s.getter)
  value : f.value = some (.text (Assignments.ascii s.title))
  actual : s.fn.own (key "name") = some (.data s.value f.writable f.enumerable f.configurable)
  effects : ∀ call, ∃ after, Properties.Probed call u s.getter (key "name")
    s.value trial f.writable after

theorem probed (ok : probe name s f = some u) : Probed name s f u := by
  obtain ⟨h,start,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,t⟩,step,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,bound,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,node,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,guarded,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  obtain ⟨flags,value⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded guarded)
  obtain ⟨w,e,c⟩ := of_decide_eq_true flags
  refine ⟨⟨h,j,t,GlobalVar.introduced start,queried step,fun call =>
    GlobalVar.placed call bound,seen (GeneratorMeta.guarded read)⟩,of_decide_eq_true value,?_,?_⟩
  · rw [w,e,c]
    exact (present s).2.1
  · rw [w]
    exact fun call => Properties.probed call (of_decide_eq_true (GeneratorMeta.guarded node))
      (present s).2.1 (present s).2.2

end JsProof.Test262.SpeciesMeta
