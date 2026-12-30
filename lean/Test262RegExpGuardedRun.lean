import Test262RegExpGuardedGuard

/-! The same handle is used across calls. Arrays and fresh matchers
grow one persistent heap. Every normal route carries a separate proof
that the computed result reaches the assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpGuarded
open Objects
open Values (Text Datum Number)
open StringScripts (World State)
open Objects.RegExpContext (Rule Term)
open RegExpShortInput (unit leading Enough)
open RegExpTemplate (text)
open RegExpSteps (ops)
open RegExpExec (execKey lastKey)
open RegExpDisplay (Original Render)
open Objects.RegExpContext.Entry (dispatch)
open StringMatchIterator (builtinExec)
open RegExpRecompile (scope ports readsFlags)
open PrimitiveHome (key)

inductive Item where
  | compare (row : Row)
  | probe (query : Probe)
  deriving Lean.ToExpr, Repr

structure Program where
  literal : String
  rows : List Item
  deriving Lean.ToExpr, Repr

def step (x : Handle) (h : World) : Item → Option World
  | .compare row => array x row h
  | .probe p => guarded p h

def execute (x : Handle) (h : World) : List Item → Option World
  | [] => some h
  | row :: rows => (step x h row).bind (fun u => execute x u rows)

def check (p : Program) :=
  ((fresh initial p.literal).bind fun a => execute a.1 a.2 p.rows).isSome

def Requires (r : Render) : List Item → Prop
  | [] => True
  | .compare _ :: xs => Requires r xs
  | .probe p :: xs => Conditions r p ∧ Requires r xs

theorem unchanged (xs : List Item) : Requires Original.pattern xs := by
  induction xs with
  | nil => exact True.intro
  | cons x _ ih =>
    cases x with
    | compare => exact ih
    | probe p =>
      refine ⟨?_,ih⟩
      unfold Conditions
      cases p.mode <;> first | exact True.intro | rfl

inductive Executed (r : Render) (x : Handle) : World → List Item → World → Prop
  | stop : Executed r x h [] h
  | array : ComparedArrays x q h u → Executed r x u xs t → Executed r x h (.compare q :: xs) t
  | probe : Guarded r p h u → (∀ (s : World) result, Continues h s result) →
      Executed r x u xs t → Executed r x h (.probe p :: xs) t

theorem executed (ok : execute x h xs = some t) (format : Requires r xs) :
    Executed r x h xs t := by
  induction xs generalizing h with
  | nil => cases ok; exact .stop
  | cons row xs ih =>
    obtain ⟨u,head,tail⟩ := Assign.bind_some_iff.mp ok
    cases row with
    | compare q => exact .array (compared head) (ih tail format)
    | probe p => exact .probe (succeeded head format.1) (caught _) (ih tail format.2)

def Verified (p : Program) :=
  ∃ x h t, Created initial p.literal x h ∧
    Executed Original.pattern x h p.rows t ∧
    ∀ r, Requires r p.rows → Executed r x h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases start : fresh initial p.literal with
  | none => rw [start] at ok; cases ok
  | some a =>
    rcases a with ⟨x,h⟩
    rw [start] at ok
    change (execute x h p.rows).isSome = true at ok
    cases result : execute x h p.rows with
    | none => rw [result] at ok; cases ok
    | some t =>
      exact ⟨x,h,t,created start,executed result (unchanged _),fun _ => executed result⟩

end JsProof.Test262.RegExpGuarded
