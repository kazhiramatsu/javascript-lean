import Test262RegExpClassCapturePattern

/-! The answer is materialized in the heap by the built-in executor.
Assign the actual array or null before reloading the binding. -/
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

variable {α : Type} {m : RegExpSetSite.Language α} {p : α}

def invoke (m : RegExpSetSite.Language α) (p : α) (i : ObjectId) (s : Text)
    (h : World) : Option (AnswerId × World) :=
  if (Method.exec.lookup i).check h then do
    let (.normal v,t) ← Strings.toText ops.strings h (.primitive (.text s)) | none
    let (.normal a,u) ← m.run p t i v | none
    return (a,u)
  else none

structure Invoked (m : RegExpSetSite.Language α) (p : α) (i : ObjectId)
    (s : Text) (h : World) (a : AnswerId) (t : World) : Prop where
  lookup : (Method.exec.lookup i).Read h
  call : ∃ v u, Strings.Coerced ops.strings h (.primitive (.text s)) .string
    ops.strings.codec.asText (.normal v,u) ∧ m.Executed p u i v (.normal a,t)

theorem invoked (ok : invoke m p i s h = some (a,t)) : Invoked m p i s h a t := by
  unfold invoke at ok
  split at ok
  next found =>
    obtain ⟨⟨result,u⟩,convert,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal v =>
      obtain ⟨⟨r,y⟩,called,done⟩ := Assign.bind_some_iff.mp rest
      cases r with
      | normal value =>
        cases done
        exact ⟨Lookup.read found,v,u,Strings.coerce_iff.mp convert,m.checked.mp called⟩
      | _ => cases done
    | _ => cases rest
  next => cases ok

def value : AnswerId → Objects.Value
  | none => .primitive .null
  | some i => .object i

def lookup (n : String) (a : AnswerId) : Lookup := ⟨globalId,key n,value a⟩

inductive Observation where
  | miss
  | size (count : Nat)
  | slot (index : Nat) (text : Text)
  deriving Lean.ToExpr

def observe (h : World) : AnswerId → Observation → Bool
  | none,.miss => true
  | some i,.size n => read h i Assign.lengthKey (.number (.ofNat n))
  | some i,.slot j s => read h i (Assign.indexKey j) (.text s)
  | _,_ => false

inductive Observed (h : World) : AnswerId → Observation → Prop where
  | miss : Observed h none .miss
  | size : Saw h i Assign.lengthKey (.number (.ofNat n)) → Observed h (some i) (.size n)
  | slot : Saw h i (Assign.indexKey j) (.text s) → Observed h (some i) (.slot j s)

theorem observed (ok : observe h a x = true) : Observed h a x := by
  cases a <;> cases x <;> first | exact .miss | exact .size (saw ok) | exact .slot (saw ok) | cases ok

def verify (n : String) (h : World) (a : AnswerId) : List Observation → Bool
  | [] => true
  | x::xs => ((lookup n a).check h && observe h a x) && verify n h a xs

inductive VerifiedReads (n : String) (h : World) (a : AnswerId) : List Observation → Prop where
  | done : VerifiedReads n h a []
  | more : (lookup n a).Read h → Observed h a x → VerifiedReads n h a xs →
      VerifiedReads n h a (x::xs)

theorem reads (ok : verify n h a xs = true) : VerifiedReads n h a xs := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨found,test⟩ := Bool.and_eq_true_iff.mp head
    exact .more (Lookup.read found) (observed test) (ih tail)

end JsProof.Test262.RegExpClassCapture
