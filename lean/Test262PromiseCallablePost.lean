import Test262PromiseCallableInspect

/-!
The raw helper computation proves the descriptor's original value and flags, read-only assignment behavior and the post-deletion absence of the tested own property. Ordinary observations leave the captured world unchanged. The Promise projection remains free of pending jobs and unhandled rejections.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseCallable
open Values Objects
open GeneratorMeta (World V Probe key num str)

def Metadata (x : Origin) (k : Key) (v : V) : Prop :=
  k = key "length" ∧ v = num x.arity ∨ k = key "name" ∧ v = str ""

theorem attributes {x : Origin} {k : Key} {old : V} {w c : Bool}
    (own : (layout x).own k = some (.data old w false c)) :
    w = false ∧ c = true ∧ Metadata x k old := by
  have member := ((layout x).mem_creationOrder k).mpr (by rw [own]; rfl)
  obtain ⟨_,_,ordered,length,name,_⟩ := metadata x
  rw [ordered,List.mem_cons,List.mem_singleton] at member
  rcases member with rfl | rfl
  · cases Option.some.inj (own.symm.trans length)
    exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · cases Option.some.inj (own.symm.trans name)
    exact ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩

structure Verified (x : Origin) (h : World) (i : ObjectId) (k : Key) (v : Datum)
    (w e c : Bool) (t : World) : Prop where
  writable : w = false
  enumerable : e = false
  configurable : c = true
  observed : Metadata x k (.primitive v)
  proof : GeneratorMeta.Probed h i k (.descriptor (some v) w e c)
    (.data (.primitive v) false false true) t
  changed : ∃ ready, GeneratorMeta.TestedWrite h.heap i k (.primitive v) false ready ∧
    GeneratorMeta.TestedDelete ready i k true t.heap
  absent : ∃ o, t.heap.node i = some o ∧ o.own k = none

theorem verified {x : Origin} {h t : World} {i : ObjectId} {k : Key} {v : Datum}
    {w e c : Bool} {d : Descriptor} (resident : Resident h i x)
    (done : (Probe.descriptor (some v) w e c).run h i k = some (d,t)) :
    Verified x h i k v w e c t := by
  have probed := GeneratorMeta.probed done
  obtain ⟨_,o,old,a,b,ready,final,node,own,desc,_,_,agree,changed,deleted,after⟩ := probed
  have shape := resident.own.symm.trans node
  cases Option.some.inj shape
  subst d
  obtain ⟨rwFlag,config,hit⟩ := attributes own
  change (decide (a = w ∧ e = false ∧ b = c) && Properties.same old (.primitive v)) = true at agree
  rw [Bool.and_eq_true,decide_eq_true_eq,Properties.same_iff] at agree
  obtain ⟨⟨rfl,hidden,rfl⟩,rfl⟩ := agree
  subst t
  subst a
  subst b
  change GeneratorMeta.TestedWrite h.heap i k (.primitive v) false ready at changed
  change GeneratorMeta.TestedDelete ready i k true final at deleted
  refine ⟨rfl,hidden,rfl,hit,GeneratorMeta.probed done,⟨ready,changed,deleted⟩,?_⟩
  obtain ⟨_,obj,_,existsAt,gone⟩ := deleted
  refine ⟨obj,existsAt,?_⟩
  cases eq : obj.own k with
  | none => rfl
  | some => rw [eq] at gone; cases gone

def Observed (x : Origin) (h : World) (i : ObjectId) (t : World) : Test → Prop
  | .nonConstructor own expected =>
    t = h ∧ own = false ∧ (∀ b, expected = some b → b = false) ∧
    gate h i = .invalidNewTarget ∧ (h.role i).constructible = false
  | .descriptor pre k v w e c =>
    (∀ n, pre = some n → num x.arity = num n) ∧ Verified x h i k v w e c t
  | .ordered => t = h ∧ (layout x).creationOrder = [key "length",key "name"] ∧
      ProxyCreate.ordered (layout x).creationOrder = true
  | .parent => t = h ∧ h.parent i = some (.object GeneratorMeta.functionProto)
  | .extensible => t = h ∧ (layout x).extensible = true

theorem observed {x : Origin} {h t : World} {i : ObjectId} {test : Test}
    (resident : Resident h i x) (helpers : h.helpers = test.requires)
    (ok : agrees h i test = true) (probe : Finished h i t (requested test)) :
    Observed x h i t test := by
  obtain ⟨ext,_,order,_,_,_,relative⟩ := metadata x
  cases test with
  | extensible => exact ⟨probe,ext⟩
  | parent => exact ⟨probe,resident.identity.2.2.1⟩
  | ordered => exact ⟨probe,order,relative⟩
  | nonConstructor p q =>
    obtain ⟨own,calls⟩ := (resident.noNew p q helpers).mp ok
    exact ⟨probe,own,calls,resident.gated.1,resident.identity.2.1⟩
  | descriptor pre k v w e c =>
    obtain ⟨_,run⟩ := probe
    refine ⟨?_,verified resident run⟩
    intro n same
    subst pre
    exact (resident.preliminary n).mp ok

structure File.Post (f : File) (helper : Helpers) (out : ResultState) : Prop where
  source : Captured (start helper) {} f.origin out.before
  host : helper = f.test.requires
  quiet : out.before.ledger.tasks.queue = [] ∧ out.before.ledger.tasks.unhandled = [] ∧
    out.before.ledger.claimed = []
  facts : Observed f.origin out.before.world out.before.id out.after f.test

theorem File.Execution.post {f : File} {helper : Helpers} {out : ResultState}
    (run : f.Execution helper out) : f.Post helper out := by
  have source := captured run.capture
  have enabled : out.before.world.helpers = helper := source.helpers
  exact ⟨source,run.harness,source.quiet,
    observed source.object (enabled.trans run.harness) run.checked run.final⟩

end JsProof.Test262.PromiseCallable
