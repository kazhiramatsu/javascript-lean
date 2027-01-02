import FlowWithScopeFile
import Test262WithScopeTailSafety

/-!
The suspended for-in computation has a projected continuation.
Record each write newest first, preserving arbitrary older writes.
The loop variable is kept separate from this journal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTailComposition
open WithScopeTail
open WithScope (Stmt Atom)
open GeneratorMeta (V)
open Flow.Linear (Code effect fetch)
variable {s t : Writes} {ctx : WithScopeTail.Context} {p : WithScopeTail.Plan}
  {m n : WithScope.Machine} {order : List String} {x : String}

abbrev Script := Code Writes Unit
def thenDo (a b : Script) := a.bind fun _ => b

def save (ws : Option Writes) : Script :=
  fetch ws fun inc => .read fun before => .write (inc ++ before) (.done ())

def branch (choice : Option Bool) (body : Script) : Script :=
  fetch choice fun yes => if yes then body else .done ()

def step (ctx : WithScopeTail.Context) (x : String) : Stmt → Script
  | .skip | .declare _ => .done ()
  | .seq a b => thenDo (step ctx x a) (step ctx x b)
  | .branch test b => branch (ctx.choose x test) (step ctx x b)
  | .put sink rhs => save (ctx.write sink rhs)
  | _ => .blocked "outside the enumeration projection"

def applyAll (ctx : WithScopeTail.Context) : List String → Script
  | [] => .done ()
  | y::rest => thenDo (step ctx y ctx.body) (applyAll ctx rest)

def Records (p : Script) (ws : Option Writes) :=
  ∀ before, effect p before = ws.map (fun inc => ((),inc ++ before))

theorem record_none : Records (.done ()) (some []) := fun _ => rfl

theorem record_write (xs : Option Writes) : Records (save xs) xs := by
  cases xs <;> intro _ <;> rfl

theorem record_seq {a b : Script} {x y : Option Writes} (left : Records a x)
    (right : Records b y) : Records (thenDo a b) (do
      let one ← x
      let two ← y
      return two ++ one) := by
  intro before
  rw [thenDo,Flow.Linear.sequence,left]
  cases x with
  | none => rfl
  | some one =>
    change effect b (one ++ before) = _
    rw [right]
    cases y with
    | none => rfl
    | some two =>
      change some ((),two ++ (one ++ before)) = some ((),two ++ one ++ before)
      rw [List.append_assoc]

theorem record_branch {a : Script} {y : Option Writes} (body : Records a y)
    (choice : Option Bool) : Records (branch choice a) (do
      if ← choice then y else return []) := by
  rcases choice with (_|_|_)
  · intro _; rfl
  · exact record_none
  · exact body

theorem record_step (ctx : WithScopeTail.Context) (x : String) (b : Stmt) :
    Records (step ctx x b) (ctx.emit x b) := by
  induction b with
  | seq _ _ left right => exact record_seq left right
  | branch _ _ ih => exact record_branch ih _
  | put => exact record_write _
  | _ => intro before; rfl

theorem recorded (ctx : WithScopeTail.Context) (order : List String) :
    Records (applyAll ctx order) (ctx.compile order) := by
  induction order with
  | nil => exact record_none
  | cons _ _ ih => exact record_seq (record_step _ _ _) ih

def Recorded (ctx : WithScopeTail.Context) (order : List String) (s : Writes) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (applyAll ctx order) [])
    (Flow.VM.start (.done ()) s)

theorem recorded_iff : Recorded ctx order s ↔ ctx.compile order = some s := by
  rw [Recorded,Flow.Linear.trace_iff,recorded]
  cases ctx.compile order with
  | none => exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | some ws =>
    change some ((),ws ++ []) = some ((),s) ↔ _
    rw [List.append_nil]
    constructor <;> intro h <;> cases h <;> rfl

theorem safe {w : Write} (ran : Recorded ctx order s) (hit : w ∈ s) : ctx.Safe w :=
  projection_safe (recorded_iff.mp ran) hit

end JsProof.Test262.WithScopeTailComposition
