import JModelGeneratorProbe
import Test262AsyncDispose

/-!
Read the two prototype links and the two symbol-dependent slots in
the same realm. The neutral receiver path is shared by the instance
check. The old edition lacks the symbol and fails before invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Disposal
open Test262 Objects AsyncMachine AsyncDispose
open GeneratorMeta (key Store V)
open Flow.Linear (Code insist)

variable {S : Type} {h t : Heap S} {i : ObjectId} {k : Key} {v : V}

def select (i : ObjectId) (k : Key) (want : V) : Code (Heap S) Unit :=
  (observe fun s => getValue s i k).bind fun got =>
    insist (decide (got = want)) (.done ())

theorem selection : Ends (select i k v) h () t ↔ Found h i k v ∧ h = t := by
  rw [select,AsyncMachine.bind]
  constructor
  · rintro ⟨x,u,read,check⟩
    obtain ⟨a,b⟩ := checked.mp check
    obtain ⟨got,rfl⟩ := observe_iff.mp read
    cases of_decide_eq_true a
    exact ⟨found got,(Flow.Runs.done_iff.mp (relation.mp b)).2⟩
  · rintro ⟨read,rfl⟩
    have take : getValue h i k = some v := by
      rw [getValue,Objects.get_iff.mp read]
      rfl
    exact ⟨v,h,observe_iff.mpr ⟨take,rfl⟩,checked.mpr ⟨by simp,relation.mpr .done⟩⟩

def link (fromId toId : Nat) : Code Store Unit :=
  (Flow.Plan.action (fun h => Lineage.direct h fromId) "prototype unavailable").bind fun got =>
    insist (decide (got = .normal (.object toId))) (.done ())

theorem linked {s u : Store} {a b : Nat} :
    Ends (link a b) s () u ↔
      Lineage.direct s a = some (.normal (.object b),s) ∧ s = u := by
  rw [link,AsyncMachine.bind]
  constructor
  · rintro ⟨x,t,read,test⟩
    obtain ⟨ok,done⟩ := checked.mp test
    cases of_decide_eq_true ok
    cases (Flow.Runs.done_iff.mp (relation.mp done)).2
    have got := action_iff.mp read
    unfold Lineage.direct at got
    cases node : s.node a <;> rw [node] at got
    · cases got
    · have same : s = u := congrArg Prod.snd (Option.some.inj got)
      cases same
      exact ⟨action_iff.mp read,rfl⟩
  · rintro ⟨read,rfl⟩
    exact ⟨_,_,action_iff.mpr read,checked.mpr ⟨by simp,relation.mpr .done⟩⟩

theorem followed {S : Type} {p q : Code S Unit} {s : S} {P Q : Prop}
    (left : ∀ {u}, Ends p s () u ↔ P ∧ s = u)
    (right : ∀ {u}, Ends q s () u ↔ Q ∧ s = u) {t : S} :
    Ends (p.bind fun _ => q) s () t ↔ (P ∧ Q) ∧ s = t := by
  rw [AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,u,a,b⟩
    obtain ⟨ok,rfl⟩ := left.mp a
    exact ⟨⟨ok,(right.mp b).1⟩,(right.mp b).2⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨(),_,left.mpr ⟨a,rfl⟩,right.mpr ⟨b,rfl⟩⟩

def locate : Code Store Unit :=
  (select 0 (key "prototype") (.object 8)).bind fun _ =>
  (link 8 2).bind fun _ =>
  (link 2 shared).bind fun _ =>
  (select symbols (key "asyncDispose") (.symbol 14)).bind fun _ =>
  select shared token (.object disposeFn)

theorem located {t : Store} : Ends locate (realm true) () t ↔ Located ∧ realm true = t :=
  followed selection (followed linked (followed linked (followed selection selection)))

theorem old_edition {t : Store} : ¬ Ends locate (realm false) () t := by
  intro run
  have result := (followed selection (followed linked (followed linked
    (followed selection selection)))).mp run
  have read := Objects.get_iff.mp result.1.2.2.2.2
  have query := edition.2.1
  rw [getValue,read] at query
  cases query

theorem probe {name : Option Values.Text} {q : GeneratorMeta.Probe}
    {d : Descriptor} {u : GeneratorMeta.World} :
    Ends (GeneratorMetaComposition.probe (owner name) (field name) q) graph d u ↔
    GeneratorMeta.Probed graph (owner name) (field name) q d u :=
  GeneratorProbe.probe_iff (by cases name <;> intro h <;> cases h)

end JsProof.JSCert.Registered.Disposal
