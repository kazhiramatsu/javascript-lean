import JModelArraySearchTrace
import Test262ArrayIncludes

/-!
On a successful includes call, prove every indexed Get and its effect,
in the order of the actual trail. The length access uses the same
lookup function. No HasProperty hook is supplied by this realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SearchIncludes
open Test262 Test262.ArrayIncludes SearchWalk
open IteratorCells (Memory literal)
open Objects.ArraySearch (Reads Trail)
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (flag key)
open ArrayThis (methodId)
open ArrayPrepare (callId)

abbrev Evidence := Memory → Objects.Key → Objects.Value → Memory → Prop

def Sound (get : Lookup) (i : Objects.ObjectId) (e : Evidence) :=
  ∀ {h k x t}, get h i k = some (.normal x,t) → e h k x t

def Index (get : Lookup) (i : Objects.ObjectId) (e : Evidence) (h : Memory) (j : Nat) (t : Memory) :=
  ∃ v, get h i (indexKey j) = some (.normal v,t) ∧ e h (indexKey j) v t

variable {get : Lookup} {i : Objects.ObjectId} {e : Evidence} {h t : Memory}
  {tr : Trail IteratorCells.State} {c : ArrayIncludes.Check}

theorem each {x w p k} (law : Sound get i e)
    (run : Reads get i x w h p tr) (normal : tr.result = .normal k) :
    Series.Path (Index get i e) h tr.keys tr.heap := by
  induction run with
  | done => exact Series.empty.mpr rfl
  | first _ hit _ => exact Series.one.mpr ⟨_,hit,law hit⟩
  | more _ hit _ _ ih => exact Series.cons.mpr ⟨_,⟨_,hit,law hit⟩,ih normal⟩
  | typeError | thrown => cases normal

def Observed (get : Lookup) (e : Evidence) (h : Memory) (i : Objects.ObjectId)
    (c : ArrayIncludes.Check) (t : Memory) :=
  ∃ u tr, receiver h = some u ∧
    (∃ j, h.node j = none ∧ h.allocate (literal []) = (j,u) ∧
      u.node j = some (literal []) ∧
      Objects.Get IteratorCells.invoke u j (key "includes") (.object j) u.nodes.length
        (.normal (.object methodId),u) ∧
      Objects.Get IteratorCells.invoke u methodId (key "call") (.object methodId) u.nodes.length
        (.normal (.object callId),u)) ∧
    Replay (ops get) u (request i c) tr ∧ tr.keys.length ≤ 16 ∧
    (tr.result.map (Objects.ArraySearch.answer .includes),tr.heap) = (.normal (flag c.want),t) ∧
    ∃ raw v n a, get u i lengthKey = some (.normal raw,v) ∧ e u lengthKey raw v ∧
      (ops get).convert v raw = some (.normal n,a) ∧
      Reads get i (.primitive c.needle)
        (Objects.ArraySearch.window .includes (Objects.ArraySearch.toLength n) none) a 0 tr ∧
      Series.Path (Index get i e) a tr.keys t

theorem observed_iff (law : Sound get i e) : Observed get e h i c t ↔ Called get h i c t := by
  constructor
  · rintro ⟨u,tr,init,_,seen,room,result,_⟩
    exact ⟨u,tr,init,replay_iff.mp seen,room,result⟩
  · rintro ⟨u,tr,init,exec,room,result⟩
    refine ⟨u,tr,init,resolved init,replay_iff.mpr exec,room,result,?_⟩
    cases exec with
    | typeError | thrown => cases result
    | @ready start q tr prep visits =>
      obtain ⟨_,_,_,_,n,a,box,raw,conv,started⟩ := Objects.ArraySearch.measured_iff.mp prep
      cases box
      have reads : Reads get i (.primitive c.needle)
          (Objects.ArraySearch.window .includes (Objects.ArraySearch.toLength n) none) a 0 tr := by
        generalize Objects.ArraySearch.toLength n = len at started ⊢
        cases started with
        | empty | omitted => exact visits.reads rfl
        | converted arg => cases arg
      refine ⟨_,_,_,_,raw,law raw,conv,reads,?_⟩
      have same : tr.heap = t := congrArg Prod.snd result
      rw [← same]
      cases status : tr.result with
      | normal => exact each law reads status
      | _ => rw [status] at result; cases result

theorem sequence_iff {A : Type} {one two : Memory → A → Memory → Prop} {xs : List A}
    (oneStep : ∀ {h x t}, two h x t ↔ one h x t) :
    ArrayIncludes.Sequence one h xs t ↔ Series.Path two h xs t := by
  refine Series.by_steps ?_ ?_
  · intros; constructor
    · intro done; cases done; rfl
    · rintro rfl; exact .done
  · intros; constructor
    · intro more
      cases more with
      | more hit rest => exact ⟨_,oneStep.mpr hit,rest⟩
    · exact fun ⟨_,hit,rest⟩ => .more (oneStep.mp hit) rest

end JsProof.JSCert.Registered.SearchIncludes
