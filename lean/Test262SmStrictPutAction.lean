import Test262SmStrictPutRead
import ObjectReflectRules
import ObjectReflectOrdinary

/-!
A fresh target cannot acquire a data property through a primitive receiver. The missing descriptor search derives both the Reflect.set completion and the subsequent in test on the unchanged heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictPut
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

def props : Objects.Compound.Property.Hooks Unit := ⟨realm,calls,fun _ _ => none⟩

def assignment (strict : Bool) (base : V) (k : String) (v : V) :=
  Assignment.Property.actions props strict (expr base) (expr (str k)) (expr v)

def ordinary (x : V) (k : String) (p : One) (h : Store) : Option Store := do
  let (.normal v,t) ← Assignment.run (assignment false x k (num p.rhs)) h | none
  guard (decide (v = num p.expected))
  pure t

def denied (x : V) (k : String) (v : V) (h : Store) : Option Store := do
  let (.typeError,t) ← Assignment.run (assignment true x k v) h | none
  pure t

theorem passed {x k p h t} (ok : ordinary x k p h = some t) :
    Assignment.Executes (assignment false x k (num p.rhs)) h (.normal (num p.expected),t) ∧
      num p.expected = num p.rhs := by
  obtain ⟨⟨c,u⟩,done,ok⟩ := unpack ok
  cases c with
  | normal v =>
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    have yes : v = num p.expected := of_decide_eq_true (guarded eq)
    rw [yes] at done
    have hit := Assignment.run_iff.mp done
    obtain ⟨_,_,_,_,rhs,_⟩ := Assignment.normal_iff.mp hit
    exact ⟨hit,(Objects.Completion.normal.inj (Prod.mk.inj (Option.some.inj rhs)).1).symm⟩
  | _ => cases ok

theorem denied_iff {x k v h t} :
    denied x k v h = some t ↔ Assignment.Executes (assignment true x k v) h (.typeError,t) := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,done,ok⟩ := unpack ok
    cases c <;> cases ok
    exact Assignment.run_iff.mp done
  · intro hit
    rw [denied,Assignment.run_iff.mpr hit];rfl

def reflectOps : Reflection.Ops Unit where
  conversion := ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩
  toPrimitive := 1
  render := fun | .text s => some s | _ => none
  attributes := ⟨calls,fun _ _ => false⟩
  dispatch := Reflection.ordinary 0 calls

def plain (x : V) := match x with | .object _ => false | _ => true

theorem cannot_create {x v h i} (missing : Search h i (key "key") h.nodes.length none)
    (primitive : plain x = true) :
    Objects.Set calls h i (key "key") v x h.nodes.length (.normal false,h) := by
  cases x with
  | object => cases primitive
  | symbol => exact ⟨none,missing,.absent .symbol⟩
  | primitive => exact ⟨none,missing,.absent .primitive⟩

theorem refused {x v h i} (missing : Search h i (key "key") h.nodes.length none)
    (primitive : plain x = true) :
    Reflection.Executes reflectOps h .write (.object i) [str "key",v,x] (.normal (flag false),h) := by
  have no := cannot_create (v:=v) missing primitive
  apply Reflection.run_iff.mp
  change Reflection.ordinary 0 calls h i (.write (key "key") v x) = _
  exact Reflection.performed_iff.mpr ⟨_,no,rfl⟩

def reflectCheck (b : Body) (x : V) (h : Store) : Option Store := do
  let (i,u) := h.allocate SmStrictReceiver.ordinaryObj
  let .none ← search u i (key "key") u.nodes.length | none
  guard (plain x && !b.result && !b.member)
  pure u

def Reflects (b : Body) (x : V) (h t : Store) :=
  let i := h.nodes.length
  h.node i = none ∧ t.node i = some SmStrictReceiver.ordinaryObj ∧
  Reflection.Executes reflectOps t .write (.object i)
    [str "key",num b.reflected,x] (.normal (flag b.result),t) ∧
  ∃ hit, Search t i (key "key") t.nodes.length hit ∧ hit.isSome = b.member ∧ hit = none

theorem reflected {b x h t} (ok : reflectCheck b x h = some t) : Reflects b x h t := by
  obtain ⟨slot,miss,ok⟩ := unpack ok
  cases slot with
  | some => cases ok
  | none =>
    obtain ⟨_,passed,ok⟩ := unpack ok
    cases ok
    obtain ⟨both,n⟩ := Bool.and_eq_true_iff.mp (guarded passed)
    obtain ⟨yes,m⟩ := Bool.and_eq_true_iff.mp both
    have no : b.member = false := (Bool.not_eq_true' _).mp n
    have denied : b.result = false := (Bool.not_eq_true' _).mp m
    have missing := search_iff.mpr miss
    unfold Reflects
    rw [no,denied]
    exact ⟨h.allocate_fresh SmStrictReceiver.ordinaryObj,h.node_allocate SmStrictReceiver.ordinaryObj,refused missing yes,none,missing,rfl,rfl⟩

end JsProof.Test262.SmStrictPut
