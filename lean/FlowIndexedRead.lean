import FlowClassOrdinaryLookup
import FlowClassLinearFallback
import FlowLinearGuard
import ObjectIteratorIndexedData

/-! The indexed data reader follows the prototype chain with the
current heap size as its bound. Absent data yields undefined. Accessors
are outside this reader and do not cause calls. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.IndexedRead
open Objects (Heap Key ObjectId)
open Objects.Iteration
open Linear (Code effect machine)
variable {S : Type} {h t : Heap S} {i : ObjectId} {k : Key} {v : Objects.Value}

def read (i : ObjectId) (k : Key) : Code (Heap S) Objects.Value :=
  .read fun h => (OrdinaryAccess.lookup i k h.nodes.length).bind fun
    | none => .done .undef
    | some ⟨_,.data v _ _ _⟩ => .done v
    | _ => .blocked "accessor in indexed data read"

theorem read_effect (i : ObjectId) (k : Key) (h : Heap S) :
    effect (read i k) h = (Indexed.read h i k).map (fun x => (x,h)) := by
  rw [read,effect,Linear.sequence,Linear.effect_of_implements
    (OrdinaryAccess.lookup_iff _ _ _),Indexed.read]
  cases Objects.search h i k h.nodes.length with
  | none => rfl
  | some hit =>
    cases hit with
    | none => rfl
    | some found => obtain ⟨_,desc⟩ := found; cases desc <;> rfl

theorem read_iff :
    Runs machine (read i k) h v t ↔ Indexed.read h i k = some v ∧ h = t := by
  rw [Linear.runs_iff,read_effect]
  cases Indexed.read h i k with
  | none => exact ⟨fun e => (nomatch e),fun e => (nomatch e.1)⟩
  | some x => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

def check (i : ObjectId) (k : Key) (v : Objects.Value) : Code (Heap S) Unit :=
  (read i k).bind fun x => Linear.require (x = v) (.done ())

theorem check_iff :
    Runs machine (check i k v) h () t ↔ Indexed.read h i k = some v ∧ h = t := by
  rw [check,Runs.bind_iff]
  constructor
  · rintro ⟨x,u,got,rest⟩
    obtain ⟨seen,rfl⟩ := read_iff.mp got
    by_cases eq : x = v
    · subst x
      rw [Linear.require,ite_eq_left rfl] at rest
      cases rest
      exact ⟨seen,rfl⟩
    · rw [Linear.require,ite_eq_right eq] at rest
      cases rest
  · rintro ⟨got,rfl⟩
    exact ⟨v,h,read_iff.mpr ⟨got,rfl⟩,by rw [Linear.require,ite_eq_left rfl]; exact .done⟩

end JsProof.Flow.IndexedRead
