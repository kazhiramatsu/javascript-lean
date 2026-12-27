import Test262AssignmentCloseRealm

/-!
Acquire the iterator before evaluating the stable target. The loaded
next method is used for IteratorStepValue. The missing value yields
undefined while done remains false. Both forms then throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment
open CompoundAccess (require_eq)

def acquire (it : Iterator) (h : World) : Option World := do
  let method ← ObjectBox.read h it.id iteratorKey
  guard (decide (method = .object it.self))
  let (.normal receiver,t) := it.call it.self (.object it.id) [] h | none
  guard (decide (receiver = .object it.id))
  let next ← ObjectBox.read t it.id (key "next")
  guard (decide (next = .object it.next))
  return t

def Acquired (it : Iterator) (h t : World) : Prop :=
  ObjectBox.read h it.id iteratorKey = some (.object it.self) ∧
  it.call it.self (.object it.id) [] h = (.normal (.object it.id),t) ∧
  ObjectBox.read t it.id (key "next") = some (.object it.next)

-- Only a declared local and a fixed, non-null member base occur.
-- Evaluating either reference is effect-free and never reads target.a.
def reference (f : Frame) (h : World) : Bool :=
  match f.entry with
  | .initializer _ => true
  | .setter target _ => (h.node target).isSome

def advance (it : Iterator) (h : World) : Option World := do
  let (.normal (.object result),t) := it.call it.next (.object it.id) [] h | none
  let done ← ObjectBox.read t result (key "done")
  guard (decide (done = flag false))
  let value ← ObjectBox.read t result (key "value")
  guard (decide (value = .undef))
  return t

def Opened (it : Iterator) (h t : World) : Prop :=
  ∃ result, it.call it.next (.object it.id) [] h = (.normal (.object result),t) ∧
    ObjectBox.read t result (key "done") = some (flag false) ∧
    ObjectBox.read t result (key "value") = some .undef

def fault (f : Frame) (strict : Bool) (h : World) : Option (Outcome State Unit) :=
  match f.entry with
  | .initializer fn => some (Outcome.map (fun _ => ())
      (targetCall f fn (if strict then .undef else .object globalThis) [] h))
  | .setter target _ =>
    (Objects.set (targetCall f) h target (key "a") .undef (.object target) h.nodes.length).map
      (Objects.Compound.setResult strict)

def Fault (f : Frame) (strict : Bool) (h : World) (error : ObjectId) (t : World) : Prop :=
  match f.entry with
  | .initializer fn =>
    targetCall f fn (if strict then .undef else .object globalThis) [] h =
      (.throwValue (.object error),t)
  | .setter target _ => Set (targetCall f) h target (key "a") .undef (.object target)
      h.nodes.length (.throwValue (.object error),t)

variable {it : Iterator} {h t : World} {f : Frame} {strict : Bool} {err : ObjectId}

theorem acquire_iff : acquire it h = some t ↔ Acquired it h t := by
  unfold acquire
  constructor
  · intro ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases call : it.call it.self (.object it.id) [] h with
    | mk status u =>
      rw [call] at ok
      cases status <;> try cases ok
      obtain ⟨_,receiver,ok⟩ := unpack ok
      obtain ⟨_,next,ok⟩ := unpack ok
      obtain ⟨_,sent,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded eq)] at read
      rw [of_decide_eq_true (guarded receiver)] at call
      rw [of_decide_eq_true (guarded sent)] at next
      exact ⟨read,call,next⟩
  · rintro ⟨read,call,next⟩
    refine repack read (repack (require_eq rfl) ?_)
    rw [call]
    exact repack (require_eq rfl) (repack next (repack (require_eq rfl) rfl))

theorem advance_iff : advance it h = some t ↔ Opened it h t := by
  unfold advance
  constructor
  · intro ok
    cases call : it.call it.next (.object it.id) [] h with
    | mk status u =>
      rw [call] at ok
      cases status <;> try cases ok
      rename_i value
      cases value <;> try cases ok
      obtain ⟨_,read,ok⟩ := unpack ok
      obtain ⟨_,eq,ok⟩ := unpack ok
      obtain ⟨_,found,ok⟩ := unpack ok
      obtain ⟨_,undefined,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded eq)] at read
      rw [of_decide_eq_true (guarded undefined)] at found
      exact ⟨_,call,read,found⟩
  · rintro ⟨_,call,read,found⟩
    rw [call]
    exact repack read (repack (require_eq rfl) (repack found (repack (require_eq rfl) rfl)))

theorem fault_iff : fault f strict h = some (.throwValue (.object err),t) ↔
    Fault f strict h err t := by
  unfold fault Fault
  cases f.entry with
  | initializer fn =>
    dsimp only
    cases targetCall f fn (if strict then .undef else .object globalThis) [] h with
    | mk status u =>
      cases status <;> constructor <;> intro ok <;> cases ok <;> rfl
  | setter target _ =>
    dsimp only
    rw [set_iff]
    cases Objects.set (targetCall f) h target (key "a") .undef (.object target) h.nodes.length with
    | none => constructor <;> intro ok <;> cases ok
    | some result =>
      cases result with
      | mk status u =>
        cases status with
        | normal yes => cases yes <;> cases strict <;> constructor <;> intro ok <;> cases ok
        | _ => constructor <;> intro ok <;> cases ok <;> rfl
end JsProof.Test262.AssignmentClose
