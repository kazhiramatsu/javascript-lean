import FlowIntrinsicAssert
import FlowIntrinsicSnapshot
import FlowIntrinsicPublish
import Test262IntrinsicOwn

/-!
A Script may first set a global alias. It then captures one own
descriptor, publishes the fresh object through a var binding, reads the
binding back, and makes assertions in source order. The holder may be
the global itself. Name separation is required only where used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicPlans
open Objects IntrinsicOwn
open GeneratorMeta (V key flag ascii)
open Flow (Runs)
variable {S A B : Type} {h t u : Heap S} {i j gl proto : ObjectId}
  {k : Key} {v x : V} {o : Object} {d : Descriptor} {b : Bool}
  {p : IntrinsicOwn.Program} {site : Address} {a : Assertion}
  {callable : ObjectId → Prop} {xs ys : List Assertion}
variable {sys : Machine S}

def capture (p : IntrinsicOwn.Program) (gl i proto : ObjectId) : Code S ObjectId :=
  seq (alias p gl) (snapshot i proto p.site.key)

theorem capture_iff (vars : Declared p h gl) :
    Runs sys (capture p gl i proto) h j t ↔
      ∃ before, Aliased p h before gl ∧
        getOwnDescriptor before i proto p.site.key = some (.normal (.object j),t) := by
  rw [capture,seq_iff]
  exact exists_congr fun _ => and_congr (alias_iff vars) snapshot_iff

def publishResult (p : IntrinsicOwn.Program) (gl j : ObjectId) : Code S Unit :=
  seq (put gl p.localKey (.object j)) (equal gl p.localKey (.object j))

theorem publish_iff (bound : HasSlot h gl p.localKey (slot .undef)) :
    Runs sys (publishResult p gl j) h () t ↔
      Published h t gl p.localKey (.object j) ∧ Reads t gl p.localKey (.object j) := by
  rw [publishResult,seq_iff]
  constructor
  · rintro ⟨_,put,read⟩
    obtain ⟨seen,rfl⟩ := equal_iff.mp read
    exact ⟨(put_iff bound).mp put,seen⟩
  · rintro ⟨pub,seen⟩
    exact ⟨_,written pub,equal_iff.mpr ⟨seen,rfl⟩⟩

def setup (p : IntrinsicOwn.Program) (gl i proto : ObjectId) : Code S ObjectId :=
  (capture p gl i proto).bind fun j =>
    seq (publishResult p gl j) (.done j)

def PublishedAt (p : IntrinsicOwn.Program) (h t : Heap S) (gl i proto j : ObjectId)
    (d : Descriptor) : Prop :=
  ∃ before allocated, Aliased p h before gl ∧
    getOwnDescriptor before i proto p.site.key = some (.normal (.object j),allocated) ∧
    Fresh before allocated proto j d ∧ j ≠ i ∧ j ≠ gl ∧
    Published allocated t gl p.localKey (.object j) ∧ Reads t gl p.localKey (.object j) ∧
    Available p t gl ∧ HasSlot t i p.site.key d ∧ t.node j = some (materialize proto d)

theorem setup_iff (sep : p.separate = true) (vars : Declared p h gl)
    (atSite : HasSlot h i p.site.key d) :
    Runs sys (setup p gl i proto) h j t ↔ PublishedAt p h t gl i proto j d := by
  rw [setup,Runs.bind_iff]
  constructor
  · rintro ⟨_,allocated,first,tail⟩
    obtain ⟨_,wrote,finish⟩ := seq_iff.mp tail
    cases finish
    obtain ⟨before,aliases,copied⟩ := (capture_iff vars).mp first
    obtain ⟨avail,bound,site⟩ := alias_kept (sys:=sys) sep vars atSite ((alias_iff vars).mpr aliases)
    obtain ⟨made,dist,kept⟩ := fresh site (sys := sys) (snapshot_iff.mpr copied)
    obtain ⟨pub,seen⟩ := (publish_iff (bound.after_alloc made)).mp wrote
    obtain ⟨_,node,_⟩ := bound
    have diff := made.distinct node
    have keys : p.site.key ≠ p.localKey := of_decide_eq_true (Bool.and_eq_true_iff.mp sep).1
    exact ⟨_,_,aliases,copied,made,dist,diff,pub,seen,avail.post sep made pub,
      pub.retained keys kept,pub.frame diff made.result⟩
  · rintro ⟨_,_,alias,snap,_,_,_,pub,seen,_⟩
    exact ⟨j,_,(capture_iff vars).mpr ⟨_,alias,snap⟩,seq_iff.mpr
      ⟨_,seq_iff.mpr ⟨_,written pub,equal_iff.mpr ⟨seen,rfl⟩⟩,.done⟩⟩

theorem PublishedAt.result (ready : PublishedAt p h t gl i proto j d) :
    t.node j = some (materialize proto d) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,obj⟩ := ready
  exact obj

def program (p : IntrinsicOwn.Program) (gl i proto : ObjectId) : Code S Unit :=
  (setup p gl i proto).bind fun j => assertions p.site i j p.checks

theorem program_iff (sep : p.separate = true) (vars : Declared p h gl)
    (atSite : HasSlot h i p.site.key d) (valid : WellFormed callable d) :
    Trace (program p gl i proto) h () t ↔
    ∃ j, PublishedAt p h t gl i proto j d ∧ Observed p.site callable t i j p.checks := by
  rw [trace_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨j,_,start,tail⟩
    have ready := (setup_iff sep vars atSite).mp start
    have obj := ready.result
    obtain ⟨ok,rfl⟩ := (assertions_iff obj valid).mp tail
    exact ⟨j,ready,ok⟩
  · rintro ⟨j,ready,ok⟩
    have obj := ready.result
    exact ⟨j,t,(setup_iff sep vars atSite).mpr ready,(assertions_iff obj valid).mpr ⟨ok,rfl⟩⟩

end JsProof.Test262.IntrinsicPlans
