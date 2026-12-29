import Test262ProxyUpdateRun

/-!
Account for each assignment and each assertion in program order.
The successful judgement records a dispatch path for every assignment
and keeps the post-operation heap even on strict rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyUpdate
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

def expect (b : Bool) (h : StoreM) : Option StoreM := if b then some h else none

def read (h : StoreM) (k : Key) (v : V) : Option StoreM :=
  match Objects.get ProxyForward.inert h targetId k (.object targetId) h.nodes.length with
  | some (.normal actual,t) => expect (Properties.same actual v) t
  | _ => none

def next (s : Section) (h : StoreM) : Action → Option StoreM
  | .assign origin k v want => assign (view s h origin) k v want
  | .target k v => read h k v
  | .empty => read h lengthKey (num 0)
  | .prevent =>
    match Integrity.ordinary.prevent h targetId with
    | some (.normal true,t) => some t
    | _ => none
  | .context true => expect (decide (some h.extra.seen = h.extra.child.map Value.object)) h
  | .context false => expect (Properties.same h.extra.seen (.object s.exposed)) h
  | .saved v => expect (Properties.same h.extra.seen v) h
  | .calls n => expect (decide (h.extra.calls = n)) h
  | .keys defined expected =>
    let ks := if defined then h.extra.defined else h.extra.own
    expect (decide (ks.reverse = expected)) h
  | .reset => some {h with extra.own := [], extra.defined := []}

def Step (s : Section) (h : StoreM) (a : Action) (t : StoreM) : Prop :=
  match a with
  | .assign origin k v want => Assigned (view s h origin) k v want t
  | .target k v => Get ProxyForward.inert h targetId k (.object targetId) h.nodes.length (.normal v,t)
  | .empty => Get ProxyForward.inert h targetId lengthKey (.object targetId) h.nodes.length (.normal (num 0),t)
  | .keys defined expected =>
    (if defined then h.extra.defined else h.extra.own).reverse = expected ∧ h = t
  | .calls n => h.extra.calls = n ∧ h = t
  | .saved v => h.extra.seen = v ∧ h = t
  | .context true => some h.extra.seen = h.extra.child.map Value.object ∧ h = t
  | .context false => h.extra.seen = .object s.exposed ∧ h = t
  | .prevent => Integrity.ordinary.prevent h targetId = some (.normal true,t)
  | .reset => {h with extra.own := [], extra.defined := []} = t

theorem expected {b h t} (ok : expect b h = some t) : b = true ∧ h = t := by
  cases b
  · cases ok
  · exact ⟨rfl,Option.some.inj ok⟩

theorem read_ok {h k v t} (ok : read h k v = some t) :
    Get ProxyForward.inert h targetId k (.object targetId) h.nodes.length (.normal v,t) := by
  rw [read] at ok
  split at ok
  next x u got =>
    obtain ⟨same,ident⟩ := expected ok
    rw [(Properties.same_iff _ _).mp same,ident] at got
    exact get_iff.mpr got
  · cases ok

theorem stepped {s h a t} (ok : next s h a = some t) : Step s h a t := by
  cases a with
  | assign => exact assigned ok
  | target | empty => exact read_ok ok
  | reset => exact Option.some.inj ok
  | prevent =>
    rw [next] at ok
    split at ok
    next u got => cases ok; exact got
    · cases ok
  | keys | calls =>
    rw [next] at ok
    exact ⟨of_decide_eq_true (expected ok).1,(expected ok).2⟩
  | saved =>
    rw [next] at ok
    exact ⟨(Properties.same_iff _ _).mp (expected ok).1,(expected ok).2⟩
  | context b =>
    cases b <;> rw [next] at ok
    · exact ⟨(Properties.same_iff _ _).mp (expected ok).1,(expected ok).2⟩
    · exact ⟨of_decide_eq_true (expected ok).1,(expected ok).2⟩

def run (s : Section) (h : StoreM) : List Action → Bool
  | [] => true
  | a::xs => match next s h a with
    | none => false
    | some t => run s t xs

inductive Trace (s : Section) : StoreM → List Action → Prop where
  | done : Trace s h []
  | more : Step s h a t → Trace s t xs → Trace s h (a::xs)

theorem ran {s h xs} (ok : run s h xs = true) : Trace s h xs := by
  induction xs generalizing h with
  | nil => exact .done
  | cons a xs ih =>
    rw [run] at ok
    split at ok
    · contradiction
    next t got => exact .more (stepped got) (ih ok)

def Program.arrays (p : Program) :=
  p.any (fun s => s.actions.any (fun a => match a with
    | .keys .. | .empty => true
    | _ => false))

def verify (arrays : Bool) (p : Program) :=
  decide (Program.arrays p = arrays) && p.all (fun s => run s s.initial s.actions)

def Passed (arrays : Bool) (p : Program) :=
  Program.arrays p = arrays ∧ ∀ s ∈ p, Trace s s.initial s.actions

theorem verified {arrays p} (ok : verify arrays p = true) : Passed arrays p := by
  rw [verify,Bool.and_eq_true,Values.checked_all] at ok
  exact ⟨of_decide_eq_true ok.1,fun s present => ran (ok.2 s present)⟩

end JsProof.Test262.ProxyUpdate
