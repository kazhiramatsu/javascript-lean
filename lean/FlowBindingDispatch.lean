import FlowBindingMachine

/-! Dispatch by binding site. The order of entering a scope and reading
the argument depends on the site. A suspended generator can leave its
body entirely unread. A for-of close protects exactly one binding and
body, leaving the outer step and the done check outside the handler. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BindingComposition
open Destructuring
open Flow (Runs)
open Flow.Effect (Implements)

def body (h : Bool) (p : Destructuring.Program) : Code Unit :=
  next (atomStep (log .entered)) fun _ => sequence (.check h) p.body

theorem body_exact (h : Bool) (p : Destructuring.Program) :
    Exact machine (body h p) (runBody h p) := by
  rw [body,runBody]
  exact chain (atomic _) fun _ => sequence_exact (test_exact h) _

def counted (h : Bool) (p : Destructuring.Program) : Option String → Code Unit
  | none => .blocked "missing loop counter"
  | some x =>
    next (atomStep (readName x)) fun
      | .num 0 => next (body h p) fun _ =>
        next (atomStep (readName x)) fun
          | .num n => atomStep (require (decide (1 ≤ n)))
          | _ => .blocked "non-numeric loop counter"
      | _ => .blocked "unexpected loop entry"

theorem counted_exact (h : Bool) (p : Destructuring.Program) (counter : Option String) :
    Exact machine (counted h p counter) (loop h p counter) := by
  cases counter with
  | none => exact unavailable
  | some x =>
    rw [counted,loop]
    apply chain (atomic _)
    intro input
    cases input with
    | num n =>
      cases n with
      | zero =>
        apply chain (body_exact h p)
        intro _
        apply chain (atomic _)
        intro out
        cases out <;> first | exact unavailable | exact atomic _
      | succ => exact unavailable
    | _ => exact unavailable

def oneOf (h : Bool) (p : Destructuring.Program) (v : Destructuring.Value) : Code Unit :=
  next (atomStep (acquire v)) fun it =>
    next (atomStep (step true it)) fun
      | none => .blocked "empty outer iterator"
      | some (x,c) => protecting c
          (next (atomStep (scope p)) fun _ =>
            next (destructure p.pattern x) fun _ => body h p)
          (next (atomStep (step true c)) fun
            | none => .done (.ok ())
            | some _ => .blocked "additional outer iteration")

theorem for_of_exact (h : Bool) (p : Destructuring.Program) (v : Destructuring.Value) :
    Exact machine (oneOf h p v) (Destructuring.forOf h p v) := by
  rw [oneOf,Destructuring.forOf]
  apply chain (atomic _)
  intro it
  apply chain (atomic _)
  rintro (_|⟨x,c⟩)
  · exact unavailable
  · apply protect_exact c closed
    · apply chain (atomic _)
      intro _
      exact chain (binding_exact _ _) fun _ => body_exact _ _
    · apply chain (atomic _)
      rintro (_|_)
      · exact value ()
      · exact unavailable

def invoke (h : Bool) (p : Destructuring.Program) (v : Destructuring.Value) : Code Unit :=
  next (atomStep (invokeSite p.site)) fun _ =>
    next (atomStep (scope p)) fun _ =>
      next (destructure p.pattern v) fun _ =>
        match p.site with
        | .loop _ counter => counted h p counter
        | _ =>
          if p.site.generator then
            next (atomStep (log .suspended)) fun _ =>
              if !p.resume then .done (.ok ()) else body h p
          else body h p

theorem invoke_exact (h : Bool) (p : Destructuring.Program) (v : Destructuring.Value) :
    Exact machine (invoke h p v) (usePattern h p v) := by
  rw [invoke,usePattern]
  apply chain (atomic _)
  intro _
  apply chain (atomic _)
  intro _
  apply chain (binding_exact _ _)
  intro _
  cases p.site <;> dsimp only
  all_goals first
    | exact counted_exact _ _ _
    | exact body_exact _ _
    | split
      · apply chain (atomic _)
        intro _
        split
        · exact value ()
        · exact body_exact _ _
      · exact body_exact _ _

def site (h : Bool) (p : Destructuring.Program) : Code Unit :=
  next (atomStep (enter p.site)) fun _ =>
    match p.site with
    | .declaration _ | .loop .. =>
      next (atomStep (scope p)) fun _ =>
        next (atomStep (expression "" p.argument)) fun v =>
          next (destructure p.pattern v) fun _ =>
            match p.site with
            | .loop _ counter => counted h p counter
            | _ => body h p
    | .forOf _ => next (atomStep (expression "" p.argument)) (oneOf h p)
    | .handler => next (atomStep (caughtValue p.argument)) (invoke h p)
    | _ => next (atomStep (expression "" p.argument)) (invoke h p)

theorem site_exact (h : Bool) (p : Destructuring.Program) :
    Exact machine (site h p) (dispatch h p) := by
  rw [site,dispatch]
  apply chain (atomic _)
  intro _
  cases p.site with
  | declaration | loop =>
    apply chain (atomic _)
    intro _
    apply chain (atomic _)
    intro _
    apply chain (binding_exact _ _)
    intro _
    first | exact counted_exact _ _ _ | exact body_exact _ _
  | forOf => exact chain (atomic _) (for_of_exact h p)
  | _ => exact chain (atomic _) (invoke_exact h p)

end JsProof.Test262.BindingComposition
