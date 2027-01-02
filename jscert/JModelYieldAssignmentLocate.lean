import JModelYieldAssignmentSlot

/-!
A hole advances without a read. A preceding binding saves its reference before reading, then commits the binding before descent into the next element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldAssignment
open Test262 Destructuring
open BindingComposition (Code Exact machine atomStep atomic value chain next unavailable)
open Yielding (Slot Saved Pause Body Suspended)

def elements (go : Find) (strict : Bool) (outer : List Cursor) :
    List Pattern → Cursor → Code Pause
  | [], _ => .blocked "empty pattern"
  | [.rest p], it => descend go strict (.rest it) outer p
  | [p], it => descend go strict (.item it) outer p
  | .hole :: tail, it => next (atomStep (readItem false it)) fun pair =>
    elements go strict outer tail pair.2
  | .bind x :: tail, it => next (atomStep (Write.resolve strict x)) fun dest =>
    next (atomStep (readItem true it)) fun pair =>
      next (atomStep (Write.put pair.1 dest)) fun _ => elements go strict outer tail pair.2
  | _, _ => .blocked "unsupported earlier element"

theorem elements_exact {g : Find} {f : Yielding.Find} (fit : Fits g f)
    (strict : Bool) (outer : List Cursor) (xs : List Pattern) (it : Cursor) :
    Exact machine (elements g strict outer xs it) (Yielding.elements f strict outer xs it) := by
  induction xs generalizing it with
  | nil => apply unavailable
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x <;> apply descent fit
    | cons y ys =>
      cases x with
      | hole =>
        apply chain (atomic _)
        rintro ⟨_,c⟩
        apply ih
      | bind =>
        apply chain (atomic _)
        intro dest
        apply chain (atomic _)
        rintro ⟨v,c⟩
        apply chain (atomic _)
        intro _
        apply ih
      | _ => apply unavailable

def locate (strict : Bool) : Nat → Find
  | 0,_,_,_ => .blocked "pattern budget"
  | n+1,.array parts,input,outer =>
    next (atomStep (acquire input)) (elements (locate strict n) strict outer parts)
  | n+1,.object [.property prop p],input,outer =>
    match input with
    | .null | .undef => atomStep (failWith .typeError)
    | _ =>
      next (atomStep (keyOf prop)) fun k =>
        descend (locate strict n) strict (.field input k) outer p
  | _,_,_,_ => .blocked "unsupported target"

theorem locate_exact (strict : Bool) (n : Nat) :
    Fits (locate strict n) (Yielding.locate strict n) := by
  induction n with
  | zero => intro _ _ _; apply unavailable
  | succ n ih =>
    intro p input outer
    cases p with
    | array =>
      apply chain (atomic _)
      intro _
      apply elements_exact ih
    | object parts =>
      cases parts with
      | nil => apply unavailable
      | cons x rest =>
        cases rest with
        | cons => cases x <;> apply unavailable
        | nil =>
          cases x with
          | property =>
            cases input with
            | null | undef => apply atomic
            | _ =>
              apply chain (atomic _)
              intro _
              apply descent ih
          | _ => apply unavailable
    | _ => apply unavailable

end JsProof.JSCert.Registered.YieldAssignment
