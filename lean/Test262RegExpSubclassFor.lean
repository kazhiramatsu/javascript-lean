import Test262RegExpSubclassBind

/-! A sequential schedule for closed sample tables. Each row is
destructured from the iterator's result, then evaluated on the resulting
heap. The next iteration sees all allocations and effects. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclass.ForOf
open Objects
open Objects.Iteration
open StringScripts (World)
open RegExpDot (layout)

variable {α : Type}

inductive Event (α : Type) where
  | enter (nested : Bool) (rows : List Row)
  | item (nested : Bool) (tag : α) (row : Row)
  | finish

def events (nested : Bool) (tag : α) (rows : List Row) : List (Event α) :=
  .enter nested rows :: rows.map (Event.item nested tag) ++ [.finish]

def initial : Scene := ⟨RegExpSubclass.initial,none,.value,0⟩

abbrev Call (α : Type) := α → Nat → World → Row → Option World
abbrev Body (α : Type) := α → Nat → World → Row → World → Prop

def next (f : Call α) (w : Scene) : Event α → Option Scene
  | .enter nested rows => if w.cursor.source.isNone then table nested rows w.heap else none
  | .item nested tag r => do
    let (i,t) ← pull w
    let h ← unpack nested r t.heap i
    let u ← f tag w.cursor.index h r
    return {t with heap := u}
  | .finish => do
    let (j,t) ← Indexed.resume25 layout w
    if ArrayBody.finished t j then some t else none

inductive Next (b : Body α) : Scene → Event α → Scene → Prop where
  | enter : w.cursor.source.isNone = true → Table nested rs w.heap t →
      Next b w (.enter nested rs) t
  | item : Pulled w i t → Unpacked nested r t.heap i h → b tag w.cursor.index h r u →
      Next b w (.item nested tag r) {t with heap := u}
  | finish : Indexed.Step (Indexed.plain layout) w (j,t) → ArrayBody.finished t j →
      Next b w .finish t

variable {f : Call α} {b : Body α}

theorem advanced (body : ∀ {tag n h r u}, f tag n h r = some u → b tag n h r u)
    (ok : next f w e = some t) : Next b w e t := by
  cases e with
  | enter =>
    rw [next] at ok
    split at ok
    next free => exact .enter free (prepared ok)
    next => cases ok
  | item =>
    rw [next] at ok
    obtain ⟨⟨_,_⟩,got,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,bound,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,called,last⟩ := Assign.bind_some_iff.mp more
    cases last
    exact .item (pulled got) (unpacked bound) (body called)
  | finish =>
    rw [next] at ok
    obtain ⟨⟨_,_⟩,ran,last⟩ := Assign.bind_some_iff.mp ok
    dsimp only at last
    split at last
    next done => cases last;exact .finish (Indexed.pure_step.mp ran) done
    next => cases last

def run (f : Call α) : Scene → List (Event α) → Option Scene
  | w,[] => some w
  | w,x :: xs => do run f (← next f w x) xs

inductive Ran (b : Body α) : Scene → List (Event α) → Scene → Prop where
  | empty : Ran b w [] w
  | more : Next b w x t → Ran b t xs u → Ran b w (x :: xs) u

theorem executed (body : ∀ {tag n h r u}, f tag n h r = some u → b tag n h r u)
    (ok : run f w xs = some u) : Ran b w xs u := by
  induction xs generalizing w with
  | nil => cases ok; exact .empty
  | cons x xs ih =>
    rw [run] at ok
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (advanced body first) (ih rest)

theorem checked (body : ∀ {tag n h r u}, f tag n h r = some u → b tag n h r u)
    (ok : (run f w xs).isSome = true) : ∃ u, Ran b w xs u := by
  cases found : run f w xs with
  | none => rw [found] at ok;cases ok
  | some t => exact ⟨t,executed body found⟩

end JsProof.Test262.RegExpSubclass.ForOf
