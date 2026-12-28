import Test262RegExpGuardRange

/-! The input expression, compilation and exec determine all result
identities. Assertions never provide captures to the matcher. Reusing
a var name overwrites its value while the heap and prior receivers
continue through every subsequent row. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGuard
open Objects
open Values (Text)
open RegExpCore (AnswerId)
open RegExpModifier (Source createRx entered Entered)
open RegExpContext (Invoked invoked invoke)
open StringScripts (World)
open StringFlags (Realm)

def call (r : Realm) (s : Source) (input : Text) : Option (AnswerId × Realm) := do
  let (p,i,t) ← createRx r s
  let (.normal a,h) ← invoke p.rule i .exec (.text input) t.heap | none
  return (a,{t with heap := h})

def Called (r : Realm) (s : Source) (input : Text) (a : AnswerId) (u : Realm) :=
  ∃ p i t, Entered r s p i t ∧
    Invoked p.rule i .exec (.text input) t.heap (.normal a,u.heap) ∧ u.scope = t.scope

theorem called (ok : call r s input = some (a,u)) : Called r s input a u := by
  obtain ⟨⟨p,i,t⟩,made,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨result,h⟩,ran,done⟩ := Assign.bind_some_iff.mp tail
  cases result with
  | normal b =>
    cases done
    exact ⟨p,i,t,entered made,invoked ran,rfl⟩
  | _ => cases done

structure Row where
  source : Source
  input : Text
  probes : List Probe
  deriving Lean.ToExpr, Repr

abbrev Program := List Row

inductive Checks (h : World) (a : AnswerId) : List Probe → Prop where
  | nil : Checks h a []
  | cons : Checked h a x → Checks h a xs → Checks h a (x :: xs)

theorem checks (ok : xs.all (probe h a) = true) : Checks h a xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (checked one) (ih more)

def run : Realm → Program → Option Realm
  | r,[] => some r
  | r,x :: xs => do
    let (a,t) ← call r x.source x.input
    if x.probes.all (probe t.heap a) then run t xs else none

inductive Ran : Realm → Program → Realm → Prop where
  | nil : Ran r [] r
  | cons {x : Row} {t : Realm} : Called r x.source x.input a t → Checks t.heap a x.probes →
      Ran t xs u → Ran r (x :: xs) u

theorem ran (ok : run r xs = some u) : Ran r xs u := by
  induction xs generalizing r with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨⟨a,t⟩,seen,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next ok => exact .cons (called seen) (checks ok) (ih rest)
    next => cases rest

def check (p : Program) := (run RegExpModifier.initial p).isSome

def Verified (p : Program) := ∃ u, Ran RegExpModifier.initial p u

theorem verified (ok : check p = true) : Verified p := by
  cases hit : run RegExpModifier.initial p with
  | none => rw [check,hit] at ok;cases ok
  | some u => exact ⟨u,ran hit⟩

end JsProof.Test262.RegExpGuard
