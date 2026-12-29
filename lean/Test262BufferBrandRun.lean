import Test262BufferBrandRealm

/-!
Every rejected call is traced in source order. The heap and any coercion log are unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBrand
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Test262.GeneratorMeta (World key str num flag fn hidden objectProto functionProto)

structure Observation where
  origin : Origin
  receiver : Objects.Value
  args : List Objects.Value
  reason : Refusal
  deriving Repr, DecidableEq

def Attempt (m : Method) (x : Origin) (o : Observation) : Prop :=
  o.origin = x ∧ o.receiver = x.receiver ∧ o.args = arguments m ∧
  matchesBrand (.byteLength false) ((lookup x.receiver).map Buffer.slots) = false ∧
  Entered m (lookup x.receiver) (.denied o.reason)

def attempt (m : Method) (x : Origin) : Option Observation := do
  guard (decide (matchesBrand (.byteLength false) ((lookup x.receiver).map Buffer.slots) = false))
  let .denied why := enter m (lookup x.receiver) | none
  return ⟨x,x.receiver,arguments m,why⟩

theorem attempt_iff : attempt m x = some o ↔ Attempt m x o := by
  constructor
  · intro ok
    unfold attempt at ok
    obtain ⟨_,denied,done⟩ := GeneratorMeta.unpack ok
    have brand := of_decide_eq_true (GeneratorMeta.guarded denied)
    cases run : enter m (lookup x.receiver) with
    | denied why =>
      rw [run] at done
      cases done
      exact ⟨rfl,rfl,rfl,brand,enter_iff.mp run⟩
    | _ => rw [run] at done; cases done
  · rintro ⟨a,b,c,d,e⟩
    obtain ⟨o,r,args,why⟩ := o
    change o = x at a
    change r = x.receiver at b
    change args = arguments m at c
    subst o r args
    rw [attempt,d,enter_iff.mpr e]
    rfl

theorem Attempt.rejects {m x o} (a : Attempt m x o)
    (callbacks : Coercions S) (s : S) :
    invoke callbacks m (lookup o.receiver) s = (.typeError,s) := by
  rw [a.2.1]
  exact before_conversion callbacks m s a.2.2.2.1

def Reference (m : Method) (x : Origin) : Prop :=
  let h := (prepare m).heap
  match x,m with
  | .borrow _,_ => Get (call m) h callee (key "call") (.object callee) 2
      (.normal (.object inheritedCall),h)
  | .direct,_ => x.receiver = .undef
  | .prototype,.getter =>
      Get (call .getter) h proto (key "immutable") (.object proto) 1 (.typeError,h)
  | .prototype,_ => Get (call m) h proto (key m.name) (.object proto) 1
      (.normal (.object callee),h)

theorem reference (m : Method) (x : Origin) : Reference m x := by
  cases x with
  | borrow => exact call_lookup m
  | direct => rfl
  | prototype =>
    cases m with
    | getter => exact accessed_prototype
    | slice | transfer => exact get_iff.mpr rfl

def collect (m : Method) : List Origin → Option (List Observation)
  | [] => some []
  | x :: rest => do
    let o ← attempt m x
    return o :: (← collect m rest)

inductive Attempts (m : Method) : List Origin → List Observation → Prop where
  | nil : Attempts m [] []
  | cons : Reference m x → Attempt m x o → Attempts m xs os → Attempts m (x :: xs) (o :: os)

theorem collect_iff : collect m xs = some os ↔ Attempts m xs os := by
  constructor
  · intro ok
    induction xs generalizing os with
    | nil => cases ok; exact .nil
    | cons x xs ih =>
      rw [collect] at ok
      obtain ⟨o,one,ok⟩ := GeneratorMeta.unpack ok
      obtain ⟨rest,many,ok⟩ := GeneratorMeta.unpack ok
      cases ok
      exact .cons (reference ..) (attempt_iff.mp one) (ih many)
  · intro ok
    induction ok with
    | nil => rfl
    | cons _ one _ ih => rw [collect,attempt_iff.mpr one,ih]; rfl

theorem Attempts.order {m xs os} (ok : Attempts m xs os) :
    os.map Observation.origin = xs ∧ os.length = xs.length := by
  induction ok with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ one _ ih =>
    rw [List.map_cons,one.1,ih.1]
    exact ⟨rfl,congrArg Nat.succ ih.2⟩

theorem Attempts.each {m xs os} (ok : Attempts m xs os)
    (callbacks : Coercions S) (s : S) :
    ∀ o ∈ os, o.args = arguments m ∧ Reference m o.origin ∧
      invoke callbacks m (lookup o.receiver) s = (.typeError,s) := by
  induction ok with
  | nil => intro o no; cases no
  | cons _ one _ ih =>
    intro o mem
    cases mem with
    | head => exact ⟨one.2.2.1,reference ..,one.rejects callbacks s⟩
    | tail _ yes => exact ih o yes

def run (_strict : Bool) (p : Program) : Option (List Observation) :=
  collect p.method p.group.attempts

structure Runs (_strict : Bool) (p : Program) (os : List Observation) : Prop where
  access : extract (initial p.method) p.method = some (callee,prepare p.method)
  callable : ((prepare p.method).role callee).callable = true
  steps : Attempts p.method p.group.attempts os

theorem run_iff : run mode p = some os ↔ Runs mode p os := by
  obtain ⟨a,b,_⟩ := extracted p.method
  exact ⟨fun h => ⟨a,b,collect_iff.mp h⟩,fun h => collect_iff.mpr h.steps⟩

theorem Runs.uniform {mode p os} (ok : Runs mode p os) (other : Bool) :
    Runs other p os := ⟨ok.access,ok.callable,ok.steps⟩

end JsProof.Test262.BufferBrand
