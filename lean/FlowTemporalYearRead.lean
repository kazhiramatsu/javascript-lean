import FlowTemporalYearPrepare

/-!
Read the inherited accessor with the newly allocated object as receiver.
A callback for any other getter fails. The slot test and the calendar
projection use the payload from precisely this creation, with no table
or expected-answer argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalYearComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalWorld
open TemporalYear
open GeneratorMeta (key str V ascii)
open Flow (Runs)
open TopLevel (Env)
variable {S : Type} {sys : Machine S} {w t u : World S} {o : Object}
  {p : TemporalYear.Program} {r : TemporalYear.Realm} {strict era : Bool}
  {ref : Option ObjectId} {y i j n : Nat} {a b : CalendarYear.Answer}
  {e f : Env}

def callback (r : TemporalYear.Realm) (v : V) : Calls S :=
  fun j _ _ h => if j = r.getter then (.normal v,h) else (.typeError,h)

theorem arbitrary {h : Heap S} {d : Option Descriptor} {v x : V} {next : Heap S}
    (seen : Objects.Read (callback r v) h (.object i) d (.normal x,next)) :
    next = h ∧ ∀ call : Calls S, call r.getter (.object i) [] h = (.normal v,h) →
      Objects.Read call h (.object i) d (.normal x,h) := by
  generalize out : (Objects.Completion.normal x,next) = result at seen
  cases seen with
  | absent => cases out; exact ⟨rfl,fun _ _ => .absent⟩
  | data => cases out; exact ⟨rfl,fun _ _ => .data⟩
  | missing => cases out; exact ⟨rfl,fun _ _ => .missing⟩
  | @getter g =>
    unfold callback at out
    split at out
    · next eq =>
      cases out
      cases eq
      refine ⟨rfl,fun call hit => ?_⟩
      rw [← hit]
      exact .getter
    · cases out

def get (r : TemporalYear.Realm) (i : ObjectId) (k : Key) (v : V) : Code S Unit :=
  .action (fun w => do
    let (.normal x,h) ← Objects.get (callback r v) w.heap i k (.object i) 2 | none
    if x = v then some ((),{w with heap := h}) else none) "missing or invalid calendar getter"

theorem get_iff {k : Key} {v : V} : Runs sys (get r i k v) w () t ↔
    (∀ call : Calls S, call r.getter (.object i) [] w.heap = (.normal v,w.heap) →
      Get call w.heap i k (.object i) 2 (.normal v,w.heap)) ∧ w = t := by
  rw [get,Runs.action_iff]
  constructor
  · intro run
    cases found : Objects.get (callback r v) w.heap i k (.object i) 2 with
    | none => rw [found] at run; cases run
    | some pair =>
      rw [found] at run
      obtain ⟨out,h⟩ := pair
      cases out with
      | throwValue | typeError => cases run
      | normal x =>
        obtain ⟨_,path,seen⟩ := Objects.get_iff.mpr found
        obtain ⟨rfl,keep⟩ := arbitrary seen
        change (if x = v then some ((),w) else none) = some ((),t) at run
        by_cases eq : x = v
        · subst x
          rw [ite_eq_left (Eq.refl v)] at run
          cases run
          exact ⟨fun call hit => ⟨_,path,keep call hit⟩,rfl⟩
        · rw [ite_eq_right eq] at run; cases run
  · rintro ⟨read,rfl⟩
    have yes := read (callback r v) (ite_eq_left rfl)
    rw [Objects.get_iff.mp yes]
    exact ite_eq_left rfl

def enterDate (p : TemporalYear.Program) (i : ObjectId) (v : V) : Code S Unit :=
  .action (fun w => do
    let (.normal _,h) ← enter w.slots (.require p.kind.family) (.object i) [] w.heap
      (fun _ _ h => some (.normal v,h)) | none
    return ((),{w with heap := h})) "Temporal receiver failed the brand check"

theorem enterDate_iff {v : V} : Runs sys (enterDate p i v) w () t ↔
    enter w.slots (.require p.kind.family) (.object i) [] w.heap
      (fun _ _ h => some (.normal v,h)) = some (.normal v,w.heap) ∧ w = t := by
  rw [enterDate,Runs.action_iff,enter]
  split
  · exact ⟨fun yes => by cases yes; exact ⟨rfl,rfl⟩,fun ⟨_,eq⟩ => by cases eq;rfl⟩
  · exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩

end JsProof.Test262.TemporalYearComposition
