import Test262StringNormalArgumentForm

/-! The callee reference is retained across argument evaluation.
Normalized forms are obtained from the actual resulting text before
the final SameValue comparison against the expected string. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringNormalArgument
open Objects
open Strings
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open StringNormalize (site)
open StringCalls (ops origin)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open PrimitiveHome (key)
open BoxedBrand (link)
open StringNormalMethod (enter Entered entered fn)
open StringMethodLoan (Site)
open StringSplit (gate gated Gate fields computed Fields slots Dense dense)

structure Row where
  value : Text
  argument : Expr
  expected : Text
  deriving Lean.ToExpr

structure Program where
  name : String
  rows : List Row
  deriving Lean.ToExpr

def step (h : World) (x : Row) : Option World := do
  let t ← method site h (text x.value)
  let (arg,u) ← evaluate t x.argument
  let (.ok value,z) ← Normalization.run 8 ops u (text x.value) (some (text arg)) | none
  if value = x.expected then some z else none

def Step (h : World) (x : Row) (z : World) :=
  ∃ t arg u, StringMethodLoan.Resolved site h (text x.value) t ∧
    Evaluated t x.argument arg u ∧
    Normalization.Normal ops u (text x.value) (some (text arg)) x.expected z

theorem stepped (ok : step h x = some z) : Step h x z := by
  obtain ⟨t,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨arg,u⟩,value,next⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,call,done⟩ := Assign.bind_some_iff.mp next
  split at done
  next v last =>
    split at done
    next same =>
      cases done
      subst v
      exact ⟨t,arg,u,found read,evaluated value,Normalization.sound call⟩
    next => cases done
  next => cases done

def rows : World → List Row → Option World
  | h,[] => some h
  | h,x::xs => do rows (← step h x) xs

inductive Ran : World → List Row → World → Prop where
  | done : Ran h [] h
  | next : Step h x t → Ran t xs u → Ran h (x::xs) u

theorem ran (ok : rows h xs = some out) : Ran h xs out := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨_,call,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped call) (ih tail)

def run (p : Program) : Option World := do rows (← enter initial p.name) p.rows
def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ h t, Entered initial p.name h ∧ Ran h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    obtain ⟨h,start,next⟩ := Assign.bind_some_iff.mp hit
    exact ⟨h,t,entered start,ran next⟩

end JsProof.Test262.StringNormalArgument
