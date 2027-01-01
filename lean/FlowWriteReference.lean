import FlowBindingFile
import Test262WriteCorrect

/-!
Destructuring assignment preserves references. A computed destination
is evaluated before fetching an element. Defaults run only after the
fetch. Nested targets begin after a value is available.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AssignmentComposition
open Destructuring
open Destructuring.Write (Destination)
open BindingComposition (Code machine Exact next atomStep atomic value chain unavailable)

abbrev Compile := Pattern → Destructuring.Value → Code Unit
abbrev Aligned (g : Compile) (f : BindValue) := ∀ p v, Exact machine (g p v) (f p v)

def member (strict : Bool) (base : Destructuring.Expr) (key : Property) :
    Code Write.Reference :=
  next (atomStep (expression "" base)) fun obj =>
    next (atomStep (keyOf key)) fun k => .done (.ok (.member obj k strict))

theorem member_exact (strict : Bool) (base : Destructuring.Expr) (key : Property) :
    Exact machine (member strict base key) (Write.member strict base key) := by
  rw [member,Write.member]
  apply chain (atomic _)
  intro _
  apply chain (atomic _)
  intro _
  exact value _

def save (d : Bool) : Pattern → Code Destination
  | .bind x => next (atomStep (Write.resolve d x)) fun r => .done (.ok (.saved r x none))
  | .member b q => next (member d b q) fun r => .done (.ok (.saved r "" none))
  | .fallback (.bind x) init =>
    next (atomStep (Write.resolve d x)) fun r => .done (.ok (.saved r x (some init)))
  | .fallback (.member b q) init =>
    next (member d b q) fun r => .done (.ok (.saved r "" (some init)))
  | p => .done (.ok (.nested p))

theorem save_exact (d : Bool) (p : Pattern) :
    Exact machine (save d p) (Write.save d p) := by
  cases p with
  | bind => apply chain (atomic _); intro _; exact value _
  | member b q => apply chain (member_exact d b q); intro _; exact value _
  | fallback target init =>
    cases target with
    | bind => apply chain (atomic _); intro _; exact value _
    | member b q => apply chain (member_exact d b q); intro _; exact value _
    | _ => exact value _
  | _ => exact value _

def deliver (f : Compile) (v : Destructuring.Value) : Destination → Code Unit
  | .nested p => f p v
  | .saved r _ none => atomStep (Write.put v r)
  | .saved r name (some init) =>
    next (atomStep (choose (.bind name) init v)) fun out => atomStep (Write.put out r)

variable {g : Compile} {f : BindValue}

theorem deliver_exact (aligned : Aligned g f) (v : Destructuring.Value) (to : Destination) :
    Exact machine (deliver g v to) (Write.deliver f v to) := by
  cases to with
  | nested p => exact aligned p v
  | saved r x init =>
    cases init with
    | none => exact atomic _
    | some init =>
      rw [deliver,Write.deliver]
      exact chain (atomic _) fun _ => atomic _

def beforeStep (d : Bool) (target : Pattern) (c : Cursor) : Code Destination :=
  (save d target).bind fun
    | .ok dest => .done (.ok dest)
    | .error e =>
      .request (.finish c (.error e)) fun _ => .done (.error e)

theorem before_exact (d : Bool) (target : Pattern) (c : Cursor) :
    Exact machine (beforeStep d target c) (Write.saveForStep d target c) := by
  intro s r t
  rw [beforeStep, Flow.Runs.bind_iff,Write.saveForStep]
  dsimp only
  constructor
  · rintro ⟨out,u,seen,more⟩
    rw [(save_exact _ _).mp seen]
    cases out with
    | ok => cases more; rfl
    | error e =>
      obtain ⟨perm,x,w,cleanup,done⟩ := Flow.Runs.request_iff.mp more
      cases done
      have op := (BindingComposition.closed c (.error e)).mp
        (Flow.Runs.send_iff.mpr ⟨perm,cleanup⟩)
      dsimp only
      rw [op]
  · cases seen : (Write.save d target).run s with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨out,u⟩ := pair
      cases out with
      | ok => intro eq; cases eq; exact ⟨_,_,(save_exact _ _).mpr seen,.done⟩
      | error e =>
        dsimp only
        cases done : (settle c (.error e)).run u with
        | none => intro bad; cases bad
        | some pair =>
          obtain ⟨x,w⟩ := pair
          intro eq
          cases eq
          obtain ⟨perm,body⟩ := Flow.Runs.send_iff.mp ((BindingComposition.closed c _).mpr done)
          exact ⟨_,_,(save_exact _ _).mpr seen,.request perm body .done⟩

end JsProof.Test262.AssignmentComposition
