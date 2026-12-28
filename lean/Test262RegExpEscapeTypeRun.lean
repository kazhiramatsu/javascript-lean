import Test262RegExpEscapeTypeArgument

/-! Assert the resolved callable's type. For each fresh call, resolve
the TypeError constructor before entering the callback, resolve the
method before argument evaluation, then check the constructor obtained
from the newly allocated error. Later assertions see the updated heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeType
open Objects
open Values (Text)
open StringScripts (World)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpEscape (errorRef escapeRefs Installed)
open Objects.RegExpEscape (invoke rejected_iff)

def constructorRef (i : ObjectId) : Lookup := ⟨i,key "constructor",.object 7⟩
def error := RegExpFault.fault 9

def observe (h : World) (a : Argument) : Option World := do
  if resolve h (errorRef :: escapeRefs) then
    let (v,t) ← argument h a
    let (.typeError,u) ← invoke t (.object 3) v | none
    let (i,w) := u.allocate error
    if (constructorRef i).check w then some w else none
  else none

def Observed (h : World) (a : Argument) (w : World) :=
  Resolved h (errorRef :: escapeRefs) ∧ ∃ v t i, Prepared h a v t ∧
    (∀ s, v ≠ .primitive (.text s)) ∧ invoke t (.object 3) v = some (.typeError,t) ∧
    t.allocate error = (i,w) ∧ t.node i = none ∧ w.node i = some error ∧
    (constructorRef i).Read w

theorem observed (ok : observe h a = some w) : Observed h a w := by
  unfold observe at ok
  split at ok
  next found =>
    obtain ⟨⟨v,t⟩,ready,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨result,u⟩,call,done⟩ := Assign.bind_some_iff.mp tail
    cases result with
    | typeError =>
      obtain ⟨no,same⟩ := rejected_iff.mp call
      subst u
      dsimp only at done
      split at done
      next read =>
        cases done
        exact ⟨resolved found,v,t,_,prepared ready,no,call,rfl,t.allocate_fresh error,
          t.node_allocate error,Lookup.read read⟩
      next => cases done
    | _ => cases done
  next => cases ok

def run : World → List Argument → Option World
  | h,[] => some h
  | h,a :: xs => (observe h a).bind fun t => run t xs

inductive Ran : World → List Argument → World → Prop where
  | nil : Ran h [] h
  | cons : Observed h a t → Ran t xs u → Ran h (a :: xs) u

theorem ran (ok : run h xs = some u) : Ran h xs u := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons a xs ih =>
    obtain ⟨t,first,more⟩ := Assign.bind_some_iff.mp ok
    exact .cons (observed first) (ih more)

structure Program where
  tag : Text
  args : List Argument
  deriving Lean.ToExpr, Repr

def check (p : Program) :=
  decide (IntrinsicType.typeOf callable (.object 5) = .primitive (.text p.tag)) &&
    (run initial p.args).isSome

def Verified (p : Program) :=
  Installed ∧ Resolved initial escapeRefs ∧
    IntrinsicType.typeOf callable (.object 5) = .primitive (.text p.tag) ∧
    ∃ w, Ran initial p.args w

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨tag,rest⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨RegExpEscape.installed,installed.1,of_decide_eq_true tag,?_⟩
  cases done : run initial p.args with
  | none => rw [done] at rest;cases rest
  | some t => exact ⟨t,ran done⟩

end JsProof.Test262.RegExpEscapeType
