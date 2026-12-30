import Test262RegExpStickyTableStart

/-! A fresh Set at each position, including one past the last code
unit. The same receiver and heap thread through all iterations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpStickyTable
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World getter)
open RegExpCore (AnswerId)
open RegExpExec (lastKey)
open RegExpExecArguments (read Saw saw)
open RegExpMatchReject (put written)
open RegExpSteps (ops)
open RegExpModifier (Source createRx Entered entered)
open RegExpContext (Literal invoke Invoked invoked)
open Objects.RegExpContext (CursorWrite cursor_write)
open Objects.RegExpContext (Rule)

def step (p : Rule) (rx : ObjectId) (s : Text) (h : World) (n : Nat) (x : Expect) :
    Option World := do
  let u ← put h rx lastKey (request n)
  if (before rx n).check u && decide (n ≤ ArraySearch.limit) then
    let (.normal a,t) ← invoke p rx .exec (.text s) u | none
    if inspect t rx a x then some t else none
  else none

def Step (p : Rule) (rx : ObjectId) (s : Text) (h : World) (n : Nat) (x : Expect) (t : World) :=
  ∃ u a, Objects.Set getter h rx lastKey (request n) (.object rx) 3 (.normal true,u) ∧
    Invoked p rx .exec (.text s) u (.normal a,t) ∧ Execution p rx n s u a t ∧ Inspected t rx a x

variable {p : Rule}

theorem stepped (flag : p.sticky = true) (valid : Text.Representable s)
    (ok : step p rx s h n x = some t) : Step p rx s h n x t := by
  obtain ⟨u,write,next⟩ := Assign.bind_some_iff.mp ok
  split at next
  next checked =>
    obtain ⟨cursor,bound⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨⟨r,z⟩,call,done⟩ := Assign.bind_some_iff.mp next
    cases r with
    | normal a =>
      dsimp only at done
      split at done
      next ok =>
        cases done
        exact ⟨u,a,written write,invoked call,
          exact_call flag (of_decide_eq_true bound) valid (RegExpMatch.Lookup.read cursor)
            (invoked call),inspected ok⟩
      next => cases done
    | _ => cases done
  next => cases next

def loop (p : Rule) (rx : ObjectId) (s : Text) : World → Nat → List Expect → Option World
  | h,_,[] => some h
  | h,n,x::xs => do loop p rx s (← step p rx s h n x) (n+1) xs

inductive Swept (p : Rule) (rx : ObjectId) (s : Text) :
    World → Nat → List Expect → World → Prop where
  | done : Swept p rx s h n [] h
  | next : Step p rx s h n x u → Swept p rx s u (n+1) xs t → Swept p rx s h n (x::xs) t

theorem swept (flag : p.sticky = true) (valid : Text.Representable s)
    (ok : loop p rx s h n xs = some t) : Swept p rx s h n xs t := by
  induction xs generalizing h n with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨u,test,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped flag valid test) (ih tail)

def entry : List Expect → Nat → Option Expect
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => entry xs n

theorem Swept.covers (actual : Swept p rx s h n xs t) (k : Nat) (bound : k < xs.length) :
    ∃ a b x, entry xs k = some x ∧ Step p rx s a (n+k) x b := by
  induction actual generalizing k with
  | done => exact False.elim (Nat.not_lt_zero _ bound)
  | next step _ ih =>
    cases k with
    | zero => exact ⟨_,_,_,rfl,step⟩
    | succ k =>
      obtain ⟨a,b,x,index,call⟩ := ih k (Nat.lt_of_succ_lt_succ bound)
      rw [Nat.succ_add,← Nat.add_succ] at call
      exact ⟨a,b,x,index,call⟩

end JsProof.Test262.RegExpStickyTable
