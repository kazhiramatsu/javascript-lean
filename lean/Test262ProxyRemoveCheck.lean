import Test262ProxyRemoveRealm

/-!
Deletion failure is an internal Boolean. Reflect delivers it in either
Script mode. The delete operator converts it to TypeError only for a
strict reference. A trap's own exception cannot discharge this proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyRemove
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open ProxyQuery (getterId setterId regexp box extras sibling)
open Proxies.Forward
open ProxyUpdate (StoreM Memory)

def Expect.strict (mode : Bool) : Expect → Bool
  | .operator _ => mode
  | .reflect _ => false
  | .strictError => true

def Expect.value : Expect → Objects.Completion Bool
  | .operator b | .reflect b => .normal b
  | .strictError => .typeError

def result (strict : Bool) : Bool → Objects.Completion Bool
  | true => .normal true
  | false => if strict then .typeError else .normal false

def accept (mode : Bool) (want : Expect) (b : Bool) :=
  decide (result (want.strict mode) b = want.value)

theorem accepted {mode want b} (ok : accept mode want b = true) (h : StoreM) :
    Deletion.enforce (want.strict mode) (.normal b,h) = (want.value,h) := by
  unfold accept at ok
  rw [← of_decide_eq_true ok]
  cases b <;> rfl

theorem strict_rejected (h : StoreM) :
    Deletion.enforce true (.normal false,h) = (.typeError,h) ∧
    Deletion.enforce false (.normal false,h) = (.normal false,h) := ⟨rfl,rfl⟩

theorem disjoint (mode : Bool) :
    accept mode (.operator false) false = !mode ∧
    accept mode (.reflect false) false = true ∧
    accept mode .strictError false = true := by
  cases mode <;> exact ⟨rfl,rfl,rfl⟩

def check (_ : Section) (h : StoreM) : Action → Option StoreM
  | .define k d =>
    match Integrity.ordinary.define h targetId k d with
    | some (.normal true,t) => some t
    | _ => none
  | .own k expected =>
    match Integrity.ordinary.own h targetId k with
    | some (.normal d,t) => if d.isSome = expected then some t else none
    | _ => none
  | .length n =>
    match Objects.get ProxyForward.inert h targetId lengthKey (.object targetId) h.nodes.length with
    | some (.normal v,t) => if Properties.same v (num n) then some t else none
    | _ => none
  | .calls n => if h.extra.calls = n then some h else none
  | .delete .. => none

def next (s : Section) (mode : Bool) (h : StoreM) (a : Action) :=
  match a with
  | .delete k want =>
    match remove s k h with
    | some (.normal b,t) => if accept mode want b then some t else none
    | _ => none
  | _ => check s h a

def Step (s : Section) (mode : Bool) (h : StoreM) (a : Action) (t : StoreM) : Prop :=
  match a with
  | .delete k want =>
    ∃ b, Removed s k h (.normal b,t) ∧
      Deletion.enforce (want.strict mode) (.normal b,t) = (want.value,t)
  | _ => check s h a = some t

theorem stepped {s mode h a t} (ok : next s mode h a = some t) : Step s mode h a t := by
  cases a with
  | delete k want =>
    rw [next] at ok
    split at ok
    next b u got =>
      split at ok
      next yes =>
        cases ok
        exact ⟨b,remove_iff.mp got,accepted yes _⟩
      · cases ok
    · cases ok
  | _ => exact ok

def run (s : Section) (mode : Bool) (h : StoreM) : List Action → Bool
  | [] => true
  | a::xs => match next s mode h a with
    | none => false
    | some t => run s mode t xs

inductive Trace (s : Section) (mode : Bool) : StoreM → List Action → Prop where
  | done : Trace s mode h []
  | more : Step s mode h a t → Trace s mode t xs → Trace s mode h (a::xs)

theorem ran {s mode h xs} (ok : run s mode h xs = true) : Trace s mode h xs := by
  induction xs generalizing h with
  | nil => exact .done
  | cons a xs ih =>
    rw [run] at ok
    split at ok
    · contradiction
    next t got => exact .more (stepped got) (ih ok)

def verify (mode : Bool) (p : Program) := p.all (fun s => run s mode s.initial s.actions)

def Passed (mode : Bool) (p : Program) := ∀ s ∈ p, Trace s mode s.initial s.actions

theorem verified {mode p} (ok : verify mode p = true) : Passed mode p := by
  rw [verify,Values.checked_all] at ok
  exact fun s present => ran (ok s present)

end JsProof.Test262.ProxyRemove
