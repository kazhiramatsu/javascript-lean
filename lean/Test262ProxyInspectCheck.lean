import Test262ProxyInspectVerify

/-!
Observation order follows the Script. A failed ordinary definition
is raised by Object.defineProperty and reaches Reflect as false.
Descriptor probes may change the target before the next command.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyInspect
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
open Objects.Properties (Fields)

def define (s : Section) (h : StoreM) (proxy : Bool) (k : Key) (d : Fields)
    (want : Expect) : Option StoreM :=
  match Mutations.define (ops s.model) 3 k d h (s.holder proxy) with
  | some (.normal ok,t) => if ok = want.status then some t else none
  | _ => none

def defined (s : Section) (h : StoreM) (proxy : Bool) (k : Key) (d : Fields)
    (want : Expect) (t : StoreM) :=
  Mutations.Defined (ops s.model) 3 k d h (s.holder proxy) (.normal want.status,t) ∧
    match want with
    | .standard => strictResult (.object (s.holder proxy)) (.normal want.status,t) =
        (.normal (.object (s.holder proxy)),t)
    | .throws => strictResult (.object (s.holder proxy)) (.normal want.status,t) = (.typeError,t)
    | .reflect b => want.status = b

theorem definition {s h proxy k d want t} (ok : define s h proxy k d want = some t) :
    defined s h proxy k d want t := by
  rw [define] at ok
  split at ok
  next b u run =>
    split at ok
    next eq =>
      subst b
      cases ok
      refine ⟨Mutations.defined_iff.mp run,?_⟩
      cases want <;> rfl
    · cases ok
  · cases ok

def elements (m : Model) (h : StoreM) (i : Nat) : List V → Option StoreM
  | [] => some h
  | v::xs => do
    let t ← equalTo m h targetId (indexKey i) v
    elements m t (i+1) xs

def next (s : Section) (h : StoreM) : Action → Option StoreM
  | .define proxy k d want => define s h proxy k d want
  | .observe k => (own s.model h s.exposed k).map Prod.snd
  | .verify proxy k wanted => verifyProperty s.model h (s.holder proxy) k wanted
  | .read k v => equalTo s.model h targetId k v
  | .equalTo proxy k v => equalTo s.model h (s.holder proxy) k v
  | .notWritable k => verifyNotWritable s.model h k
  | .array xs => do
    let t ← equalTo s.model h targetId lengthKey (num xs.length)
    elements s.model t 0 xs
  | .calls n => if h.extra.calls = n then some h else none
  | .prevent =>
    match Integrity.ordinary.prevent h targetId with
    | some (.normal true,t) => some t
    | _ => none

def Step (s : Section) (h : StoreM) (a : Action) (t : StoreM) :=
  match a with
  | .define proxy k d want => defined s h proxy k d want t
  | .observe k => ∃ d, Mutations.Reported (ops s.model) 3 k h s.exposed (.normal d,t)
  | .verify proxy k wanted =>
    ∃ d u, Mutations.Reported (ops s.model) 3 k h (s.holder proxy) (.normal d,u) ∧
      verifyProperty s.model h (s.holder proxy) k wanted = some t
  | _ => next s h a = some t

theorem stepped {s h a t} (ok : next s h a = some t) : Step s h a t := by
  cases a with
  | define => exact definition ok
  | observe k =>
    rw [next] at ok
    cases eq : own s.model h s.exposed k with
    | none => rw [eq] at ok;cases ok
    | some result =>
      rw [eq] at ok
      obtain ⟨d,u⟩ := result
      cases ok
      exact ⟨d,reported eq⟩
  | verify proxy k wanted =>
    rw [next] at ok
    have e := ok
    unfold verifyProperty at e
    obtain ⟨⟨d,u⟩,got,_⟩ := Assign.bind_some_iff.mp e
    exact ⟨d,u,reported got,ok⟩
  | _ => exact ok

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

inductive Support where
  | bare
  | helpers
  | compare
  deriving DecidableEq, Lean.ToExpr, Repr

def uses (kind : Support) (p : Program) :=
  let prop := p.any fun s => s.actions.any fun a => match a with
    | .verify .. | .notWritable .. | .equalTo .. => true
    | _ => false
  let arr := p.any fun s => s.actions.any fun a => match a with
    | .array .. => true
    | _ => false
  decide (prop = decide (kind = .helpers)) && decide (arr = decide (kind = .compare))

def verify (kind : Support) (p : Program) :=
  uses kind p && p.all (fun s => run s s.initial s.actions)

def Passed (kind : Support) (p : Program) :=
  uses kind p = true ∧ ∀ s ∈ p, Trace s s.initial s.actions

theorem verified {kind p} (ok : verify kind p = true) : Passed kind p := by
  rw [verify,Bool.and_eq_true,Values.checked_all] at ok
  exact ⟨ok.1,fun s present => ran (ok.2 s present)⟩

end JsProof.Test262.ProxyInspect
