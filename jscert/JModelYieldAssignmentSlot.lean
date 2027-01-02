import Test262YieldCorrect
import FlowWriteBody

/-!
A property target suspends with its pending slot untouched. A default initializer must first read that slot and establish that the value was undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldAssignment
open Test262 Destructuring
open BindingComposition (Code Exact machine atomStep atomic value chain next unavailable)
open Yielding (Slot Saved Pause Body Suspended)

def read : Slot → Code (Destructuring.Value × List Cursor)
  | .item it =>
    next (atomStep (readItem true it)) fun pair => .done (.ok (pair.1,[pair.2]))
  | .rest it =>
    next (atomStep (restValues it)) fun vs =>
      next (atomStep (allocate (.array vs))) fun v => .done (.ok (v,[]))
  | .field x k =>
    next (atomStep (Write.sourceRead x k)) fun v => .done (.ok (v,[]))

theorem read_exact (slot : Slot) : Exact machine (read slot) slot.read := by
  cases slot with
  | item =>
    apply chain (atomic _)
    intro pair; cases pair; exact value _
  | rest => exact chain (atomic _) fun _ => chain (atomic _) fun _ => value _
  | field => exact chain (atomic _) fun _ => value _

def pause (op : Saved) (outer : List Cursor) : Code Pause :=
  next (atomStep (log .suspended)) fun _ => .done (.ok ⟨op,outer⟩)

theorem pause_exact (op : Saved) (outer : List Cursor) :
    Exact machine (pause op outer) (Yielding.interrupt op outer) :=
  chain (atomic _) fun _ => value _

abbrev Find := Pattern → Destructuring.Value → List Cursor → Code Pause

def descend (go : Find) (strict : Bool) (source : Slot) (outer : List Cursor) :
    Pattern → Code Pause
  | .member base (.computed (.atom (.read "yield"))) =>
    next (atomStep (expression "" base)) fun v => pause (.property v source) outer
  | .fallback inner (.atom (.read "yield")) =>
    next (AssignmentComposition.save strict inner) fun dest =>
      next (read source) fun
        | (.undef,more) => pause (.defaultValue dest) (more ++ outer)
        | _ => .blocked "default initializer was skipped"
  | p => next (read source) fun pair => go p pair.1 (pair.2 ++ outer)

abbrev Fits (g : Find) (f : Yielding.Find) :=
  ∀ p v stack, Exact machine (g p v stack) (f p v stack)

theorem fallback (g : Find) (f : Yielding.Find) (strict : Bool) (source : Slot)
    (outer : List Cursor) (inner : Pattern) :
    Exact machine (descend g strict source outer (.fallback inner (.atom (.read "yield"))))
      (Yielding.descend f strict source outer (.fallback inner (.atom (.read "yield")))) := by
  rw [descend,Yielding.descend]
  apply chain (AssignmentComposition.save_exact _ _)
  intro dest
  apply chain (read_exact _)
  rintro ⟨v,more⟩
  cases v with
  | undef => exact pause_exact _ _
  | _ => exact unavailable

theorem descent {g : Find} {f : Yielding.Find} (fit : Fits g f)
    (strict : Bool) (source : Slot) (outer : List Cursor) (p : Pattern) :
    Exact machine (descend g strict source outer p) (Yielding.descend f strict source outer p) := by
  have ordinary (target : Pattern)
      (a : ∀ x, target ≠ .member x (.computed (.atom (.read "yield"))))
      (b : ∀ x, target ≠ .fallback x (.atom (.read "yield"))) :
      Exact machine (descend g strict source outer target)
        (Yielding.descend f strict source outer target) := by
    rw [descend.eq_3 _ _ _ _ _ a b,Yielding.descend.eq_3 _ _ _ _ _ a b]
    apply chain (read_exact _)
    rintro ⟨v,more⟩
    exact fit _ _ _
  have yes (e : Destructuring.Expr) : Decidable (e = .atom (.read "yield")) := by
    cases e with
    | atom a =>
      cases a with
      | read x =>
        by_cases h : x = "yield"
        · subst x; exact .isTrue rfl
        · exact .isFalse (fun e => by cases e; exact h rfl)
      | _ => exact .isFalse (fun e => by cases e)
    | _ => exact .isFalse (fun e => by cases e)
  cases p with
  | member base q =>
    cases q with
    | key => apply ordinary <;> intro x eq <;> cases eq
    | computed e =>
      cases yes e with
      | isTrue h =>
        subst e
        rw [descend,Yielding.descend]
        apply chain (atomic _)
        intro _; apply pause_exact
      | isFalse h =>
        apply ordinary
        · intro _ eq; cases eq; exact h rfl
        · intro _ eq; cases eq
  | fallback inner e =>
    cases yes e with
    | isTrue h => subst e; apply fallback
    | isFalse h =>
      apply ordinary
      · intro _ eq; cases eq
      · intro _ eq; cases eq; exact h rfl
  | _ => apply ordinary <;> intro x eq <;> cases eq

end JsProof.JSCert.Registered.YieldAssignment
