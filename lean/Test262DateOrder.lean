import Test262DateOrderObserve

/-!
An invalid time does not short-circuit the argument conversions.
Check the return value, observable callbacks, and a subsequent getTime
on the same instance, in a concrete initial realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateOrder
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable.Example (table)
open TemporalLex (Tokens lexAll)
open GeneratorMeta (unpack guarded)

def attempt (p : Program) (env : Scope) (w : World Nat) : Option (World Nat) := do
  guard (p.method.listed && decide (p.method.arity ≠ 0))
  let vs ← env.args p.args
  let (.normal ns,t) ← convert (coerce env) (supplied p.method vs) w | none
  guard (decide (edit p.method .invalid ns = some .leave))
  guard (inspect t.heap p.goal && time t)
  return t

def check (p : Program) : Bool :=
  let (env,w) := install p.bindings (prepare p.goal)
  (attempt p env w).isSome

structure Executed (p : Program) (env : Scope) (w : World Nat) (args : List V) (t : World Nat) : Prop where
  start : DateRealm.Created table.realm initial .invalid date born
  setup : Installed p.bindings (prepare p.goal) env w
  zero : w.heap.extra = 0
  path : DateTable.Invoked table p.method w date
  refs : env.args p.args = some args
  write : Update p.method (coerce env) w date args (.normal .invalid) t
  effects : Observed t.heap p.goal
  saved : DateRealm.Holds table.realm t date .invalid
  final : DateTable.Read table t date .getTime .invalid .invalid

def Verified (p : Program) :=
  ∃ env w args t, install p.bindings (prepare p.goal) = (env,w) ∧ Executed p env w args t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check] at ok
  cases eq : install p.bindings (prepare p.goal) with
  | mk env w =>
    rw [eq] at ok
    have got : (attempt p env w).isSome = true := ok
    have result : ∃ t, attempt p env w = some t := by
      cases h : attempt p env w with
      | some t => exact ⟨t,rfl⟩
      | none => rw [h] at got; cases got
    obtain ⟨t,go⟩ := result
    rw [attempt] at go
    obtain ⟨_,allowed,go⟩ := unpack go
    obtain ⟨args,refs,go⟩ := unpack go
    obtain ⟨⟨c,u⟩,calls,go⟩ := unpack go
    cases c with
    | normal ns =>
      obtain ⟨_,change,go⟩ := unpack go
      obtain ⟨_,post,last⟩ := unpack go
      cases last
      obtain ⟨listed,arity⟩ := Bool.and_eq_true_iff.mp (guarded allowed)
      obtain ⟨effects,final⟩ := Bool.and_eq_true_iff.mp (guarded post)
      obtain ⟨setup,pre,obj,zero⟩ := ready eq
      obtain ⟨saved,read⟩ := read_time final
      refine ⟨env,w,args,t,eq,created,setup,zero,DateTable.invoked pre listed obj.node,refs,
        ?_,observed effects,saved,read⟩
      exact Update.normal (a := .leave) obj.slot (of_decide_eq_true arity)
        (converted calls) (of_decide_eq_true (guarded change))
    | _ => cases go

def Claim.array : Claim → Bool
  | .count _ => false
  | .items _ => true

def Pass (array strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ p.goal.array = array ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    {array : Bool} (helpers : p.goal.array = array) (ok : check p = true) (strict : Bool) : Pass array strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,helpers,verified ok⟩

end JsProof.Test262.DateOrder
