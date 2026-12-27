import Test262AsyncParamsSyntax
import Test262AsyncSyntax

/-!
ECMA-262 edition 16, §§9.1.1.1, 10.2.11, 8.6.
All names are installed as uninitialized bindings before the first
initializer runs. The local association list contains the completed
prefix only. It takes precedence over similarly named globals. An
increment is confined to an admitted numeric global initially equal
to zero. Repeated increments retain their temporal order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncParams
open Async (undef)

abbrev Bindings := List (String × Async.Value)
abbrev Result := Except Fault Async.Value

structure World where
  assigned : Bindings := []
  writes : List String := []

def number (n : Nat) := Async.Value.scalar (.number (Values.Number.ofNat n))

def hits (x : String) : List String → Nat
  | [] => 0
  | y::ys => if x = y then hits x ys + 1 else hits x ys

theorem hits_snoc (x y : String) (xs : List String) :
    hits x (xs ++ [y]) = hits x xs + (if x = y then 1 else 0) := by
  induction xs with
  | nil => by_cases h : x = y <;> simp only [List.nil_append,hits,h] <;> rfl
  | cons z zs ih =>
    rw [List.cons_append,hits,hits,ih]
    by_cases h : x = z
    · rw [ite_eq_left h,ite_eq_left h,Nat.add_right_comm]
    · rw [ite_eq_right h,ite_eq_right h]

theorem hits_le (x : String) (xs : List String) : hits x xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [hits,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le.step ih

def World.global (g : Globals) (w : World) (x : String) : Result :=
  match globalAt g x with
  | some .counter => .ok (number (hits x w.writes))
  | some .object => .ok (.object 0)
  | some .methodOwner => .ok (.object 1)
  | none => .error .reference

def find (x : String) : Bindings → Option Async.Value
  | [] => none
  | (y,v)::rest => if x = y then some v else find x rest

def read (g : Globals) (names : List String) (w : World) (x : String) : Result :=
  match find x w.assigned with
  | some value => .ok value
  | none => if names.contains x then .error .reference else w.global g x

theorem prior_binding {w : World} {x : String} {v : Async.Value}
    (known : find x w.assigned = some v) (g : Globals) (names : List String) :
    read g names w x = .ok v := by rw [read,known]

theorem uninitialized {w : World} {x : String} {names : List String}
    (waiting : find x w.assigned = none) (declared : names.contains x = true) (g : Globals) :
    read g names w x = .error .reference := by
  rw [read,waiting]
  dsimp only
  rw [ite_eq_left declared]

theorem no_outer_capture {x : String} {names : List String} (declared : names.contains x = true)
    (g : Globals) (k : Global) :
    read ((x,k)::g) names {} x = .error .reference := uninitialized rfl declared _

def eval (g : Globals) (names : List String) (w : World) : Term → Result
  | .undef => .ok undef
  | .null => .ok (.scalar .null)
  | .nan => .ok (.scalar (.number .nan))
  | .flag b => .ok (.scalar (.flag b))
  | .num n => .ok (number n)
  | .text s => .ok (.scalar (.text s))
  | .read x => read g names w x

def arguments (g : Globals) : List Term → Except Fault (List Async.Value)
  | [] => .ok []
  | x::xs => do
    let v ← eval g [] {} x
    return v::(← arguments g xs)

def runDefault (g : Globals) (names : List String) (w : World) : Default → Result
  | .term term => eval g names w term
  | .throwing => .error .test
  | .increment x => .ok (number (hits x w.writes + 1))

def supplied (input : Option Async.Value) : Async.Value := input.getD undef

def missing (input : Option Async.Value) : Bool :=
  match supplied input with
  | .scalar .undef => true
  | _ => false

theorem missing_iff (input : Option Async.Value) :
    missing input = true ↔ input = none ∨ input = some undef := by
  cases input with
  | none => exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
  | some v =>
    cases v with
    | scalar x =>
      cases x with
      | undef => exact ⟨fun _ => .inr rfl,fun _ => rfl⟩
      | _ =>
        constructor
        · intro h; cases h
        · rintro (h|h) <;> cases h
    | _ =>
      constructor
      · intro h; cases h
      · rintro (h|h) <;> cases h

end JsProof.Test262.AsyncParams
