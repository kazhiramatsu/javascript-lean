import ObjectRegExpFlagsLaws
import ObjectProxyDispatch
import ObjectAssignPlan

/-! RegExp.prototype.flags with an arbitrary receiver-aware [[Get]].
Each operation can update the heap or throw. Instantiating it with
ordinary get yields the original collect exactly. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFlags.Through
open Values (Text)
variable {S : Type}

abbrev Reader (S : Type) := Heap S → ObjectId → Key → Value → Option (Outcome S Value)

def walk (read : Reader S) (i : ObjectId) : List Flag → Heap S → Option (Outcome S Text)
  | [],h => some (.normal [],h)
  | f :: fs,h => do
    let first ← read h i f.key (.object i)
    first.bind fun v t =>
      (walk read i fs t).map (Outcome.map (prepend f (Properties.truthy v)))

inductive Visited (read : Reader S) (i : ObjectId) : List Flag → Heap S → Outcome S Text → Prop
  | done : Visited read i [] h (.normal [],h)
  | error : read h i f.key (.object i) = some (.typeError,t) →
      Visited read i (f :: fs) h (.typeError,t)
  | thrown : read h i f.key (.object i) = some (.throwValue v,t) →
      Visited read i (f :: fs) h (.throwValue v,t)
  | next : read h i f.key (.object i) = some (.normal v,t) →
      Visited read i fs t out →
      Visited read i (f :: fs) h (out.map (prepend f (Properties.truthy v)))

theorem exactWalk {read : Reader S} (ok : walk read i fs h = some out) :
    Visited read i fs h out := by
  induction fs generalizing h out with
  | nil => cases ok;exact .done
  | cons f fs ih =>
    rw [walk] at ok
    obtain ⟨⟨r,u⟩,a,b⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | typeError => cases b;exact .error a
    | throwValue v => cases b;exact .thrown a
    | normal v =>
      obtain ⟨q,c,p⟩ := Assign.map_some b
      cases p
      exact .next a (ih c)

theorem Visited.replay {read : Reader S} (ok : Visited read i fs h out) :
    walk read i fs h = some out := by
  induction ok with
  | done => rfl
  | error a => rw [walk,a];rfl
  | thrown a => rw [walk,a];rfl
  | next a _ ih =>
    rw [walk,a]
    change (walk _ _ _ _).map _ = _
    rw [ih]
    rfl

theorem ordinary (call : Calls S) (i fuel : Nat) (fs : List Flag) (h : Heap S) :
    walk (fun u j k r => get call u j k r fuel) i fs h = collect call i fuel fs h := by
  induction fs generalizing h with
  | nil => rfl
  | cons f fs ih =>
    rw [walk,collect]
    cases get call h i f.key (.object i) fuel with
    | none => rfl
    | some out =>
      obtain ⟨r,u⟩ := out
      cases r with
      | typeError | throwValue => rfl
      | normal v =>
        change (walk _ _ _ _).map _ = (collect _ _ _ _ _).map _
        rw [ih]

end JsProof.Objects.RegExpFlags.Through
