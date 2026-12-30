import Test262IdentifierPropsAccess

/-!
A dense array of primitive text keys. The bound and current property
name are checked at each iteration. Every array key must be installed,
but the property definition order may differ from the array order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierProps
open JsProof.Values (Text)
open JsProof.Objects
open Directive (key number)

def atIndex : List Text → Nat → Option Text
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => atIndex xs n

theorem head_at (before : List Text) (x : Text) (after : List Text) :
    before.length < (before ++ x :: after).length ∧
    atIndex (before ++ x :: after) before.length = some x := by
  induction before with
  | nil => exact ⟨Nat.zero_lt_succ _,rfl⟩
  | cons _ _ ih => exact ⟨Nat.succ_lt_succ ih.1,ih.2⟩

inductive Visits (l : Layout) (f : Form) (array : List Text) :
    Nat → List Text → Memory → Memory → Prop where
  | stop : i = array.length → Visits l f array i [] m m
  | next : i < array.length → atIndex array i = some x → Checked l f x m t →
      Visits l f array (i+1) xs t u → Visits l f array i (x::xs) m u

def run (f : Form) : Memory → List Text → Memory
  | m,[] => m
  | m,x::xs => run f (visit f m x) xs

def actions (f : Form) : List Text → List Event
  | [] => []
  | x::xs =>
    if f.pair then ⟨x,receiver,[]⟩::⟨x,receiver,[zero]⟩::actions f xs else actions f xs

theorem trace (f : Form) (m : Memory) (xs : List Text) :
    (run f m xs).unsupported = m.unsupported ∧
    (run f m xs).calls = m.calls ++ actions f xs := by
  induction xs generalizing m with
  | nil => exact ⟨rfl,(List.append_nil _).symm⟩
  | cons x xs ih =>
    obtain ⟨ok,events⟩ := ih (visit f m x)
    rw [run,ok,events,actions,visit]
    cases f.pair with
    | false => exact ⟨rfl,rfl⟩
    | true =>
      refine ⟨rfl,?_⟩
      change ((m.calls ++ [_]) ++ [_]) ++ _ = _
      rw [List.append_assoc,List.append_assoc]
      rfl

theorem last_write (m : Memory) (xs : List Text) (x : Text) :
    (run .accessor m (xs ++ [x])).test = literal x := by
  induction xs generalizing m with
  | nil => rfl
  | cons y ys ih => exact ih _

theorem plain (f : Form) (data : f.pair = false) (m : Memory) (xs : List Text) :
    run f m xs = m := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [run,visit,data];exact ih

theorem visits {l : Layout} {f : Form} {xs : List Text} (base : Ordinary l)
    (fields : Defined l f xs) (before : List Text) (m : Memory) :
    Visits l f (before ++ xs) before.length xs m (run f m xs) := by
  induction xs generalizing m before with
  | nil => exact .stop (by rw [List.append_nil])
  | cons x xs ih =>
    obtain ⟨bound,read⟩ := head_at before x xs
    refine .next bound read (checked base (fields x (.head _)) _) ?_
    have more := ih (fun y mem => fields y (.tail _ mem)) (before ++ [x]) (visit f m x)
    rw [List.append_assoc,List.length_append] at more
    exact more

def AllSeen (arr names : List Text) := ∀ x ∈ arr, x ∈ names

def Complete (form : Form) (names arr : List Text) :=
  let l := build form {} names
  Built form {} names l ∧ Ordinary l ∧ Defined l form names ∧
    ∀ m, Visits l form arr 0 arr m (run form m arr) ∧
    (run form m arr).unsupported = m.unsupported ∧
    (run form m arr).calls = m.calls ++ actions form arr

theorem executed (f : Form) {names arr : List Text}
    (distinct : Distinct names) (covered : AllSeen arr names) :
    Complete f names arr := by
  obtain ⟨built,ordinary,defined⟩ := build_ok f
    (l:={}) ⟨rfl,rfl,rfl,Nat.le_refl _⟩ (fun _ _ => rfl) distinct
  exact ⟨built,ordinary,defined,fun m =>
    ⟨visits ordinary (fun x h => defined x (covered x h)) [] m,trace _ _ _⟩⟩

end JsProof.Test262.IdentifierProps
