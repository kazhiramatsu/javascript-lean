import ObjectProxyRedefine
import ObjectProxyAssign
import Test262EnumerateOwnCollect

/-! Ordinary and transparent proxy paths share an ordinary target.
Every missing trap is read afresh from the empty handler. A present
trap is outside this fragment and cannot yield a successful update. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.EnumerateValuesRecord
open Objects Values DescriptorScripts
open Objects.Proxies (Method)

def trapKey (m : Proxies.Method) : Key := .string (Assignments.ascii (match m with
  | .keys => "ownKeys" | .own => "getOwnPropertyDescriptor"
  | .read => "get" | .write => "set" | .define => "defineProperty"
  | .setPrototype => "setPrototypeOf" | .preventExtensions => "preventExtensions"
  | .isExtensible => "isExtensible"))

def probe (h : Store) (i : ObjectId) (m : Proxies.Method) :=
  Objects.get invoke h i (trapKey m) (.object i) h.nodes.length

def trap (h : Store) (i : ObjectId) (m : Proxies.Method) :
    Outcome State (Option ObjectId) :=
  match probe h i m with
  | some (.normal (.primitive .undef),t) => (.normal none,t)
  | _ => (.typeError,h)

def base : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ i => if i == 3 then .live 1 2 else .ordinary
    lookup := trap}

def proxyOps : Integrity.Proxy.Hooks State :=
  ⟨base,fun h _ _ _ => (.typeError,h),fun h _ _ _ => (.typeError,h),
    fun h _ _ _ _ _ => (.typeError,h)⟩

def ops : Objects.Enumerate.Ops State :=
  ⟨Proxies.methods base invoke,EnumerateOwn.factory⟩

def initial : Store := ⟨[{},normalObject,normalObject,{}],{}⟩

def receiverId (proxy : Bool) : ObjectId := if proxy then 3 else 1

inductive Change where
  | write (key : Key) (s : DescriptorScripts.Scalar)
  | define (key : Key) (descriptor : DescriptorScripts.Expr)
  deriving Repr, Lean.ToExpr

structure Block where
  proxy : Bool
  changes : List Change
  expected : List DescriptorScripts.Scalar
  deriving Repr, Lean.ToExpr

abbrev Program := List Block

def define (proxy : Bool) (h : Store) (k : Key) (d : Objects.Properties.Fields) :
    Option (Outcome State Bool) :=
  Integrity.Proxy.define proxyOps h (receiverId proxy) k d

theorem forwarded {proxy h t k d} (ok : define proxy h k d = some (.normal true,t)) :
    ∃ s, (proxy = false ∧ s = h ∨ proxy = true ∧
      probe h 2 .define = some (.normal .undef,s)) ∧ Proxies.Redefined.Applied s 1 k d t := by
  cases proxy with
  | false => exact ⟨h,.inl ⟨rfl,rfl⟩,Proxies.Redefined.applied ok⟩
  | true =>
    change Integrity.Proxy.define proxyOps h 3 k d = some (.normal true,t) at ok
    have read : ∃ s, probe h 2 .define = some (.normal .undef,s) := by
      have absent : ∀ a, trap h 2 .define ≠ (.typeError,a) := by
        intro a err
        unfold Integrity.Proxy.define at ok
        rw [Proxies.dispatch] at ok
        change ((trap h 2 .define).bind _) = _ at ok
        rw [err] at ok
        cases ok
      unfold trap at absent
      cases raw : probe h 2 .define with
      | none => rw [raw] at absent; exact False.elim (absent h rfl)
      | some p =>
        obtain ⟨out,s⟩ := p
        rw [raw] at absent
        cases out with
        | normal v =>
          cases v with
          | primitive d =>
            cases d with
            | undef => exact ⟨s,rfl⟩
            | _ => exact False.elim (absent h rfl)
          | _ => exact False.elim (absent h rfl)
        | _ => exact False.elim (absent h rfl)
    obtain ⟨s,seen⟩ := read
    have missing : proxyOps.base.lookup h 2 .define = (.normal none,s) := by
      change trap h 2 .define = _
      unfold trap
      rw [seen]
      rfl
    exact ⟨s,.inr ⟨rfl,seen⟩,Proxies.Redefined.forwarded_define
      (target := 1) (handler := 2) rfl rfl missing ok⟩

end JsProof.Test262.EnumerateValuesRecord
