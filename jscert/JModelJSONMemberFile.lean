import JModelJSONCall
import Test262JSONMember

/-!
Separate ordinary [[Get]] from Object.getPrototypeOf. All call
dispatchers and all boxing realms must give the same result and final
heap. A fresh descriptor witness is retained even for __proto__.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONMemberFile
open Test262 JSONMember Objects
open AsyncMachine (Ends)
open GeneratorMeta (V Store)
open Flow.Linear (Code)

def read (hooks : Calls Unit) (i : ObjectId) (k : Key) : Code Store (Objects.Completion V) :=
  .action (fun h => Objects.get hooks h i k (.object i) 1) "missing own member"

def prototype (r : Boxing.Realm Unit) (i : ObjectId) : Code Store (Objects.Completion V) :=
  .action (fun h => Lineage.objectGet r h (.object i)) "missing prototype"

def Own (h : Store) (i : ObjectId) (k : Key) (v : V) :=
  (∃ o, h.node i = some o ∧ o.own k = some (.fresh v)) ∧
  ∀ hooks, Ends (read hooks i k) h (.normal v) h

theorem own {h i k v} : Own h i k v ↔ OwnRead h i k v := by
  refine and_congr .rfl (forall_congr' fun hooks => ?_)
  rw [read,ImmutableMachine.action,get_iff]

inductive Visit (h : Store) (i : ObjectId) : Claim → Prop where
  | base (get : ∀ r, Ends (prototype r i) h (.normal (.object 0)) h) : Visit h i .objectPrototype
  | array (member : Own h i k (.object j))
      (load : Ends (ImmutableMachine.ask (fun s : Store => s.node j)) h o h)
      (born : JSONHeap.ArrayBirth j o) : Visit h i (.array k)
  | same (member : Own h i k (.primitive d))
      (literal : Ends (IsolatedRead.demand x.eval) () d ()) : Visit h i (.same k x)

theorem visit {h i c} : Visit h i c ↔ Seen h i c := by
  constructor
  · intro run
    cases run with
    | base get => exact .prototype fun r => ImmutableMachine.action.mp (get r)
    | array mem read born => exact .array (own.mp mem) (ImmutableMachine.query.mp read).1 born
    | same mem lit =>
      rw [IsolatedRead.trace,IsolatedRead.asked] at lit
      exact .same (own.mp mem) lit
  · intro seen
    cases seen with
    | prototype get => exact .base fun r => ImmutableMachine.action.mpr (get r)
    | array mem read born => exact .array (own.mpr mem) (ImmutableMachine.query.mpr ⟨read,rfl⟩) born
    | same mem lit =>
      exact .same (own.mpr mem) (by rw [IsolatedRead.trace,IsolatedRead.asked]; exact lit)

def Evidence (p : JSONMember.Program) :=
  p.claims.isEmpty = false ∧ ∃ i h,
    JSONCall.Call none (.scalar (.plain (.text p.source))) (.normal (.object i) h) ∧
    JSONHeap.Created h ∧ ∀ c ∈ p.claims, Visit h i c

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  and_congr .rfl (exists_congr fun _ => exists_congr fun _ => and_congr JSONCall.call
    (and_congr .rfl (forall_congr' fun _ => forall_congr' fun _ => visit)))

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONMember.Pass strict src ↔ Accepted sys s JSONMember.lexAll JSONMember.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONMemberFile
