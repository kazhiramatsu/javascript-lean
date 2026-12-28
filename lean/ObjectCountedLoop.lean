import ObjectGlobalBindingRules
import NumberOrder

/-!
A counted Script loop with a fresh var, Number literals, strictly less
than comparison and postfix ++. The body is parameterized by a transition
on state separate from the projected counter. It can keep effects, but
cannot change the counter. Increment is exact at the binary64 unit scale.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Objects.CountedLoop
open Values (Number)
open TopLevel (Env globalWrite varProperty)
variable {S : Type}

def value (x : Nat) : Value := .primitive (.number (.ofNat x))

def Increment (n : Nat) : Prop :=
  ∃ a b, (Number.ofNat n).finiteUnits = some (false,a) ∧
    (Number.ofNat 1).finiteUnits = some (false,b) ∧
    (Number.ofNat (n+1)).finiteUnits = some (false,a+b)

theorem exact_increment {n : Nat} (small : n+1 ≤ 2^53) : Increment n := by
  refine ⟨_,_,Number.natural_exact (Nat.le_trans (Nat.le_succ n) small),
    Number.natural_exact (by decide : 1 ≤ 2^53),?_⟩
  rw [Number.natural_exact small,Nat.add_mul]

def compare (i n : Nat) := (Number.ofNat i).lt (.ofNat n)

abbrev Transition (S : Type) := Nat → S → S → Prop

inductive Runs (strict : Bool) (key : Key) (limit : Nat) (body : Transition S) :
    Nat → Env → S → Env → S → Prop where
  | stop : env.read (.script strict) key = some (value i) → compare i limit = false →
      Runs strict key limit body i env s env s
  | more : env.read (.script strict) key = some (value i) → compare i limit = true →
      body i s t → Increment i →
      env.assign (.script strict) key (value (i+1)) = some next →
      Runs strict key limit body (i+1) next t finalEnd out →
      Runs strict key limit body i env s finalEnd out

def Preserves (old new : Env) (key : Key) :=
  new.locals = old.locals ∧ new.target.prototype = old.target.prototype ∧
    ∀ k, k ≠ key → new.target.own k = old.target.own k

structure Finished (env : Env) (key : Key) (strict : Bool) (limit : Nat) (after : Env) : Prop where
  read : after.read (.script strict) key = some (value limit)
  descriptor : after.target.own key = some (varProperty (value limit))
  kept : Preserves env after key

theorem keeps (env : Env) (key : Key) (v : Value) :
    Preserves env (globalWrite env key v) key :=
  ⟨rfl,rfl,fun _ ne => Object.own_put_other _ ne _⟩

theorem chain {a b c : Env} {key : Key} (ab : Preserves a b key) (bc : Preserves b c key) :
    Preserves a c key :=
  ⟨bc.1.trans ab.1,bc.2.1.trans ab.2.1,fun k ne => (bc.2.2 k ne).trans (ab.2.2 k ne)⟩

theorem Finished.before {a b c : Env} {key : Key} {strict limit}
    (h : Finished b key strict limit c) (ok : Preserves a b key) :
    Finished a key strict limit c := ⟨h.read,h.descriptor,chain ok h.kept⟩

def Declared (env : Env) (key : Key) (strict : Bool) (start : Nat) (ready : Env) :=
  ∃ initial, env.declare (.script strict) key .variable = some initial ∧
    initial.read (.script strict) key = some .undef ∧
    initial.assign (.script strict) key (value start) = some ready

theorem declared {env : Env} {key : Key} (missing : TopLevel.find key env.locals = none)
    (fresh : env.target.own key = none) (openForWrite : env.target.extensible = true)
    (strict : Bool) (n : Nat) :
    Declared env key strict n (globalWrite (globalWrite env key .undef) key (value n)) :=
  ⟨_,TopLevel.declare_script missing fresh openForWrite strict,
    TopLevel.read_script missing ..,TopLevel.assign_script missing ..⟩

end JsProof.Objects.CountedLoop
