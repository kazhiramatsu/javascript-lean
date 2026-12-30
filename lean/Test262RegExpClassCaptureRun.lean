import Test262RegExpClassCaptureExec

/-! One global declaration and arbitrary repeated var initializers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpClassCapture
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open RegExpLiveCursor (place Placed placed safe)
open RegExpSteps (ops)
open RegExpSetSite (Literal createRx entered Entered)
open RegExpCursor (Method)
open RegExpCore (Code AnswerId)
open RegExpExecArguments (read Saw saw)
open RegExpExec (lastKey)

structure Row where
  source : Literal
  subject : Text
  expected : List Observation
  deriving Lean.ToExpr

structure Program where
  name : String
  rows : List Row
  deriving Lean.ToExpr

def step (n : String) (r : StringFlags.Realm) (x : Row) : Option StringFlags.Realm := do
  let (code,i,u) ← createRx language r x.source
  let (a,t) ← invoke language code i x.subject u.heap
  let h ← place t n (value a)
  if verify n h a x.expected then some {u with heap := h} else none

def Step (n : String) (r : StringFlags.Realm) (x : Row) (y : StringFlags.Realm) :=
  ∃ code i u a t, Entered language r x.source code i u ∧
    Invoked language code i x.subject u.heap a t ∧
    Placed t n (value a) y.heap ∧ VerifiedReads n y.heap a x.expected ∧ y.scope = u.scope

theorem stepped (ok : step n r x = some y) : Step n r x y := by
  obtain ⟨⟨code,i,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨a,t⟩,call,next⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨h,bind,done⟩ := Assign.bind_some_iff.mp next
  split at done
  next valid =>
    cases done
    exact ⟨code,i,u,a,t,entered made,invoked call,placed bind,reads valid,rfl⟩
  next => cases done

def execute (n : String) : StringFlags.Realm → List Row → Option StringFlags.Realm
  | r,[] => some r
  | r,x :: xs => do execute n (← step n r x) xs

inductive Ran (n : String) : StringFlags.Realm → List Row → StringFlags.Realm → Prop where
  | done : Ran n r [] r
  | next : Step n r x u → Ran n u xs t → Ran n r (x::xs) t

theorem ran (hit : execute n r rows = some t) : Ran n r rows t := by
  induction rows generalizing r with
  | nil => cases hit;exact .done
  | cons x xs ih =>
    obtain ⟨u,call,tail⟩ := Assign.bind_some_iff.mp hit
    exact .next (stepped call) (ih tail)

def start (n : String) := GlobalVar.introduce globalId RegExpModifier.initial.heap (key n)

def run (p : Program) : Option StringFlags.Realm := do
  let h ← start p.name
  execute p.name ⟨h,{}⟩ p.rows

def check (p : Program) := !p.rows.isEmpty && (run p).isSome

def Verified (p : Program) :=
  p.rows.isEmpty = false ∧ ∃ h t, (∀ strict,
    GlobalVar.Introduced globalId strict RegExpModifier.initial.heap (key p.name) h) ∧
    Ran p.name ⟨h,{}⟩ p.rows t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,done⟩ := Bool.and_eq_true_iff.mp ok
  cases hit : run p with
  | none => rw [hit] at done;cases done
  | some t =>
    obtain ⟨h,decl,worked⟩ := Assign.bind_some_iff.mp hit
    exact ⟨(by cases e : p.rows.isEmpty <;> rw [e] at valid <;> first | rfl | cases valid),h,t,GlobalVar.introduced decl,ran worked⟩

end JsProof.Test262.RegExpClassCapture
