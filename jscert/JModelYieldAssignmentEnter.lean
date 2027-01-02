import JModelYieldAssignmentLocate

/-!
The declaration pass creates the generator handle. The first request evaluates the source and suspends with the active locals and loop cursor. The caller observes a separate local environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldAssignment
open Test262 Destructuring
open BindingComposition (Code Exact machine atomStep atomic value chain next unavailable)
open Yielding (Slot Saved Pause Body Suspended)

open AssignmentComposition (many many_exact)

def setup (p : Yielding.Task) : Code Unit :=
  next (many (fun d => atomStep (Write.declaration d)) p.setup) fun _ =>
    next (atomStep (Write.resolve true p.generator)) fun
      | .mutable x => next (atomStep (allocate (.generator none))) fun v =>
        atomStep (writeGlobal x v)
      | _ => .blocked "generator binding"

theorem setup_exact (p : Yielding.Task) : Exact machine (setup p) (Yielding.start p) := by
  rw [setup,Yielding.start]
  apply chain (many_exact (fun _ => atomic _) _)
  intro _
  apply chain (atomic _)
  intro dest
  cases dest with
  | mutable => apply chain (atomic _); intro _; apply atomic
  | _ => apply unavailable

def enter (d : Bool) (b : Body) : Code (Pause × Option Cursor) :=
  next (atomStep snapshot) fun s =>
    next (atomStep (require s.locals.isEmpty)) fun _ =>
    match b.form with
    | .assignment lhs name =>
      next (atomStep (changeState fun s =>
        {s with locals := [(lhs,some .undef),(name,some .undef)]})) fun _ =>
        next (atomStep (expression name b.input)) fun source =>
          next (atomStep (initLocal name source)) fun _ =>
            next (atomStep (readName name)) fun v =>
              next (locate d 24 b.target v []) fun paused => .done (.ok (paused,none))
    | .loop counter =>
      next (atomStep (changeState fun s =>
        {s with locals := [(counter,some (.num 0))]})) fun _ =>
        next (atomStep (expression "" b.input)) fun v =>
          next (atomStep (acquire v)) fun
            | .array [x] => next (atomStep (step true (.array [x]))) fun
              | some (item,it) =>
                next (locate d 24 b.target item []) fun paused => .done (.ok (paused,some it))
              | _ => .blocked "outer iterator exhausted"
            | _ => .blocked "outer iterator shape"

theorem enter_exact (d : Bool) (b : Body) :
    Exact machine (enter d b) (Yielding.enter d b) := by
  rw [enter,Yielding.enter]
  apply chain (atomic _)
  intro s
  apply chain (atomic _)
  intro _
  cases b.form with
  | assignment =>
    apply chain (atomic _); intro _
    apply chain (atomic _); intro _
    apply chain (atomic _); intro _
    apply chain (atomic _); intro _
    apply chain (locate_exact d 24 _ _ _); intro _
    apply value
  | loop =>
    apply chain (atomic _); intro _
    apply chain (atomic _); intro _
    apply chain (atomic _)
    intro it
    cases it with
    | array xs =>
      cases xs with
      | nil => apply unavailable
      | cons x xs =>
        cases xs with
        | cons => apply unavailable
        | nil =>
          apply chain (atomic _)
          intro item
          cases item with
          | none => apply unavailable
          | some pair =>
            obtain ⟨_,_⟩ := pair
            apply chain (locate_exact d 24 _ _ _); intro _
            apply value
    | _ => apply unavailable

def first (d : Bool) (b : Body) : Code Suspended :=
  next (enter d b) fun saved =>
    next (atomStep snapshot) fun s =>
      next (atomStep (changeState fun t => {t with locals := []})) fun _ =>
        .done (.ok ⟨saved.1,s.locals,saved.2⟩)

theorem first_exact (d : Bool) (b : Body) :
    Exact machine (first d b) (Yielding.firstRequest d b) := by
  apply chain (enter_exact _ _)
  rintro ⟨_,_⟩
  apply chain (atomic _); intro _
  apply chain (atomic _); intro _
  apply value

theorem detached {d : Bool} {b : Body} {s t : Destructuring.State} {p : Pause} {it : Option Cursor}
    (ok : Flow.Runs machine (enter d b) s (.ok (p,it)) t) :
    Flow.Runs machine (first d b) s (.ok ⟨p,t.locals,it⟩) {t with locals := []} :=
  (first_exact d b).mpr (Yielding.yield_frame ((enter_exact d b).mp ok))

end JsProof.JSCert.Registered.YieldAssignment
