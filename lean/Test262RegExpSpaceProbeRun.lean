import Test262RegExpSpaceProbeCall

/-! Left-to-right execution retains allocations between assertions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpSpaceProbe
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpLiveCursor (place Placed placed safe)
open RegExpSteps (ops)
open RegExpSetSite (Literal createRx entered Entered)
open RegExpClassCapture (invoke invoked Invoked)
open RegExpCore (Class AnswerId)

structure Program where
  name : String
  args : List Nat
  rows : List Row
  deriving Lean.ToExpr

def execute (n : String) (s : Text) : StringFlags.Realm → List Row → Option StringFlags.Realm
  | r,[] => some r
  | r,x::xs => do execute n s (← step n s r x) xs

inductive Ran (n : String) (s : Text) : StringFlags.Realm → List Row → StringFlags.Realm → Prop where
  | done : Ran n s r [] r
  | next : Step n s r x u → Ran n s u xs t → Ran n s r (x::xs) t

theorem ran (hit : execute n s r rows = some t) : Ran n s r rows t := by
  induction rows generalizing r with
  | nil => cases hit;exact .done
  | cons x xs ih =>
    obtain ⟨u,call,tail⟩ := Assign.bind_some_iff.mp hit
    exact .next (stepped call) (ih tail)

def run (p : Program) : Option StringFlags.Realm := do
  let (s,h) ← setup p.name p.args
  execute p.name s ⟨h,{}⟩ p.rows

def check (p : Program) := !p.rows.isEmpty && (run p).isSome

def Verified (p : Program) := p.rows.isEmpty = false ∧
  ∃ s h t, Setup p.name p.args s h ∧ Ran p.name s ⟨h,{}⟩ p.rows t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,done⟩ := Bool.and_eq_true_iff.mp ok
  cases hit : run p with
  | none => rw [hit] at done;cases done
  | some t =>
    obtain ⟨⟨s,h⟩,decl,worked⟩ := Assign.bind_some_iff.mp hit
    exact ⟨(by cases e : p.rows.isEmpty <;> rw [e] at valid <;> first | rfl | cases valid),s,h,t,
      prepared decl,ran worked⟩

end JsProof.Test262.RegExpSpaceProbe
