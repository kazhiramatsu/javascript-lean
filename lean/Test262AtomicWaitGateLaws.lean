import Test262AtomicWaitGateFlow

/-!
The operational exit rule is equivalent to a precise trace for every callback observer and every waiting implementation. In particular a poisoned index can never run on a private wait, but a private notification still converts its count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitGate
open Objects.TypedArrays (Element Fixed Witness)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)

/-- No future queue implementation or suspension permission can affect a
stopped call. Any observer can retain the state before the operation. -/
def Stops (l : Layout) (defs : Declarations) (c : Call) (a : Answer) (log : List Event) :=
  ∀ (S : Type) (mark : Record S) (resume : Resume S) s,
    c.eval l defs mark resume s = (a.value,log.foldl mark s)

def remember : Record (List Event) := fun trace e => trace ++ [e]

theorem remembered (log start : List Event) :
    log.foldl remember start = start ++ log := by
  induction log generalizing start with
  | nil => rw [List.foldl_nil,List.append_nil]
  | cons head tail ih => rw [List.foldl_cons,ih,remember,List.append_assoc]; rfl

theorem Answer.injective (eq : a.value = Answer.value b) : a = b := by
  cases a <;> cases b <;> cases eq <;> rfl

theorem route_iff {c : Call} :
    c.route l defs = ⟨.done a,log⟩ ↔ Stops l defs c a log := by
  constructor
  · intro result S mark resume s
    rw [← Call.sound,result]; rfl
  · intro complete
    have eq := complete _ remember (fun _ s => (.ok 1,s)) []
    rw [← Call.sound] at eq
    cases actual : c.route l defs with
    | mk next seen =>
      rw [actual,Route.replay,remembered,remembered,List.nil_append,List.nil_append] at eq
      cases next with
      | pending _ => cases a <;> cases eq
      | done b =>
        obtain ⟨same,trace⟩ := Prod.mk.inj eq
        cases Answer.injective same
        cases trace
        rfl

theorem Stops.unique (first : Stops l defs c a log) (second : Stops l defs c b more) :
    a = b ∧ log = more := by
  have eq := (route_iff.mpr first).symm.trans (route_iff.mpr second)
  cases eq; exact ⟨rfl,rfl⟩

theorem Stops.history (ok : Stops l defs c a log) (resume : Resume (List Event)) (prior : List Event) :
    c.eval l defs remember resume prior = (a.value,prior ++ log) := by
  rw [ok _ remember resume prior,remembered]

theorem Stops.memory (ok : Stops l defs c a log) (resume : Resume (Objects.DataViews.Bytes × S))
    (mark : Record S) (h : Objects.DataViews.Bytes) (s : S) :
    c.eval l defs (fun t e => (t.1,mark t.2 e)) resume (h,s) =
      (a.value,h,log.foldl mark s) := by
  rw [ok _ _ resume (h,s)]
  clear ok
  induction log generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (mark s e)

theorem ready {l : Layout} (op : AtomicAccess.Op) (valid : op.waits = true → l.shared = true) :
    AtomicAccess.validate op l.target = some ⟨l.fixed.record,l.count⟩ := by
  refine AtomicAccess.checked_iff.mpr ⟨rfl,l.fixed.length,?_,valid⟩
  cases l with | mk big shared count => cases big <;> rfl

theorem private_wait (mode big : Bool) (n : Nat) (defs : Declarations) (x y z : Arg) :
    Stops ⟨big,false,n⟩ defs ⟨x,.wait mode y z⟩ (.raised .typeError) [] := by
  apply route_iff.mp
  have bad : AtomicAccess.validate (Tail.wait mode y z).op (Layout.mk big false n).target = none := by
    unfold AtomicAccess.validate
    dsimp only [Layout.target]
    rw [Fixed.length]
    cases mode <;> cases big <;> rfl
  rw [Call.route,bad]

theorem notify_index (l : Layout) (defs : Declarations) (hook : Poison) (count : Arg) :
    Stops l defs ⟨.trap hook,.notify count⟩ (.raised .test262Error)
      [.convert .index,.call .index hook hook.args (hook.reason defs)] := by
  apply route_iff.mp
  rw [Call.route,ready _ (by intro eq;cases eq)]
  rfl

theorem notify_count (l : Layout) (positive : 0 < l.count) (defs : Declarations) (hook : Poison) :
    Stops l defs ⟨.natural 0,.notify (.trap hook)⟩ (.raised .test262Error)
      [.convert .index,.convert .count,.call .count hook hook.args (hook.reason defs)] := by
  apply route_iff.mp
  rw [Call.route,ready _ (by intro eq;cases eq)]
  change (Route.prepend _ (if 0 < l.count then _ else _)) = _
  rw [ite_eq_left positive]
  rfl

theorem private_zero (big : Bool) (n : Nat) (positive : 0 < n) (defs : Declarations) (count : Nat) :
    Stops ⟨big,false,n⟩ defs ⟨.natural 0,.notify (.natural count)⟩ .zero
      [.convert .index,.convert .count] := by
  apply route_iff.mp
  rw [Call.route,ready _ (by intro eq;cases eq)]
  change (Route.prepend _ (if 0 < n then _ else _)) = _
  rw [ite_eq_left positive]
  rfl

end JsProof.Test262.AtomicWaitGate
