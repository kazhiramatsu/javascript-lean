import Test262UnicodeRead
import Test262UnicodeDeclarations

/-!
The small evaluator keeps only the history of integer writes. Its
simulation theorem works over every fresh, extensible global object.
A successful assertion must read the recorded value from that object.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode.Read
open Values Objects Objects.TopLevel

abbrev Writes := List (Text × Nat)

def value (n : Nat) : Objects.Value := .primitive (.number (Number.ofNat n))

def lookup (x : Text) : Writes → Option Nat
  | [] => none
  | (y,v)::tail => if y = x then some v else lookup x tail

def observed (history : Writes) (x : Text) (n : Nat) :=
  decide (lookup x history = some n)

def execute (history : Writes) : List Command → Bool
  | [] => true
  | .declare _ none :: rest => execute history rest
  | .declare x (some n) :: rest => execute ((x,n)::history) rest
  | .same x n :: rest => observed history x n && execute history rest
  | .unlessEqual x n :: rest => observed history x n && execute history rest

def apart (x : Text) : List Text → Bool
  | [] => true
  | y::ys => decide (x ≠ y) && apart x ys

theorem apart_sound {x xs} (ok : apart x xs = true) : x ∉ xs := by
  induction xs with
  | nil => intro hit; cases hit
  | cons y ys ih =>
    have h := Bool.and_eq_true_iff.mp ok
    intro hit
    cases hit with
    | head => exact of_decide_eq_true h.1 rfl
    | tail _ m => exact ih h.2 m

def unique : List Text → Bool
  | [] => true
  | x::xs => apart x xs && unique xs

theorem nodup {xs} (good : unique xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have h := Bool.and_eq_true_iff.mp good
    exact List.nodup_cons.mpr ⟨apart_sound h.1,ih h.2⟩

inductive Trace (strict : Bool) : Env → List Command → Env → Prop where
  | done : Trace strict env [] env
  | noInit : Trace strict env rest last → Trace strict env (.declare key none :: rest) last
  | init : env.assign (.script strict) (.string key) (value n) = some nextEnv →
      Trace strict nextEnv rest last → Trace strict env (.declare key (some n) :: rest) last
  | same : env.read (.script strict) (.string key) = some (value n) →
      Trace strict env rest last → Trace strict env (.same key n :: rest) last
  | skip : env.read (.script strict) (.string key) = some (value n) →
      Trace strict env rest last → Trace strict env (.unlessEqual key n :: rest) last

def CellAt (env : Env) (x : Text) (v : Objects.Value) :=
  TopLevel.find (.string x) env.locals = none ∧
    env.target.own (.string x) = some (varProperty v)

def Aligned (env : Env) (history : Writes) :=
  ∀ x n, lookup x history = some n → CellAt env x (value n)

variable {env : Env} {history : Writes} {x : Text} {n : Nat}

theorem put (ok : Aligned env history) (slot : CellAt env x .undef) (n : Nat) :
    Aligned (globalWrite env (.string x) (value n)) ((x,n)::history) := by
  intro y m hit
  rw [lookup] at hit
  split at hit
  · next e =>
    cases e
    cases hit
    exact ⟨slot.1,Object.own_put ..⟩
  · next different =>
    have h := ok y m hit
    have ne : Key.string y ≠ Key.string x := fun eq => different (Key.string.inj eq.symm)
    exact ⟨h.1,(Object.own_put_other _ ne _).trans h.2⟩

theorem compare (strict : Bool) (ok : Aligned env history) (hit : observed history x n = true) :
    env.read (.script strict) (.string x) = some (value n) := by
  have h := ok x n (of_decide_eq_true hit)
  simp only [Env.read,h.1,h.2,varProperty]

def Pending (env : Env) (xs : List Text) := ∀ k ∈ xs, CellAt env k .undef

theorem simulate (strict : Bool) {cs : List Command} (distinct : (declared cs).Nodup)
    (valid : Pending env (declared cs)) (ok : Aligned env history) (run : execute history cs = true) :
    ∃ last, Trace strict env cs last := by
  induction cs generalizing env history with
  | nil => exact ⟨env,.done⟩
  | cons cmd rest ih =>
    cases cmd with
    | declare name val =>
      have pair := List.nodup_cons.mp distinct
      have one := valid name (.head _)
      have tail : Pending env (declared rest) := fun y hit => valid y (.tail _ hit)
      cases val with
      | none =>
        obtain ⟨last,t⟩ := ih pair.2 tail ok run
        exact ⟨last,.noInit t⟩
      | some m =>
        have kept : Pending (globalWrite env (.string name) (value m)) (declared rest) := by
          intro y hit
          have old := tail y hit
          have ne : Key.string y ≠ Key.string name := by
            intro same
            exact pair.1 (Key.string.inj same ▸ hit)
          exact ⟨old.1,(Object.own_put_other _ ne _).trans old.2⟩
        obtain ⟨last,t⟩ := ih pair.2 kept (put ok one m) run
        refine ⟨last,.init ?_ t⟩
        simp only [Env.assign,one.1,one.2,varProperty,globalWrite]
    | same key m =>
      have h := Bool.and_eq_true_iff.mp run
      obtain ⟨last,t⟩ := ih distinct valid ok h.2
      exact ⟨last,.same (compare strict ok h.1) t⟩
    | unlessEqual key m =>
      have h := Bool.and_eq_true_iff.mp run
      obtain ⟨last,t⟩ := ih distinct valid ok h.2
      exact ⟨last,.skip (compare strict ok h.1) t⟩

end JsProof.Test262.Unicode.Read
