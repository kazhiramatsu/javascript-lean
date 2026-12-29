import Test262ProxyKeyOrderMissing

/-! The expected list appears only in the final comparison.
The run records the actual property keys supplied to the isolated
callback, including keys for which the callback returned undefined. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ProxyKeyOrder
open Objects
open IntegrityHandler (proxy)

inductive Action where
  | integrity (task : Integrity.Task)
  | gather (which : Collection)
  deriving Repr, Lean.ToExpr

structure Script where
  entries : List Entry
  before : Option Integrity.Level
  trap : Trap
  action : Action
  deriving Repr, Lean.ToExpr

structure Program where
  script : Script
  expected : List Key
  deriving Repr, Lean.ToExpr

def perform (m : Trap) (h : World) : Action → Option World
  | .gather c => gather m h c
  | .integrity task => do
    let (.normal ok,t) ← Integrity.run (ops m) h proxy task | none
    match task with
    | .set _ => if ok then some t else none
    | .check _ => some t

def Performed (m : Trap) (h t : World) : Action → Prop
  | .gather c => Gathered m h c t
  | .integrity task =>
    ∃ b v, Integrity.Runs (ops m) h proxy task (.normal b,t) ∧
      Integrity.apply (ops m) h (.object proxy) task = some (.normal v,t)

theorem performed {m : Trap} {h t : World} {a : Action} (ok : perform m h a = some t) :
    Performed m h t a := by
  cases a with
  | gather => exact gathered ok
  | integrity task =>
    obtain ⟨⟨result,u⟩,eq,ok⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal b =>
      cases task with
      | set level =>
        cases b with
        | false => cases ok
        | true =>
          cases ok
          exact ⟨true,.object proxy,Integrity.run_iff.mp eq,by rw [Integrity.apply,eq];rfl⟩
      | check level =>
        cases ok
        exact ⟨b,.primitive (.flag b),Integrity.run_iff.mp eq,by rw [Integrity.apply,eq];rfl⟩
    | _ => cases ok

def run (s : Script) : Option World := do
  let start ← fill (initial s.trap) s.entries
  let prepared ← prepare start s.before
  perform s.trap prepared s.action

def Executed (s : Script) (t : World) :=
  ∃ start prepared, Initialized (initial s.trap) s.entries start ∧
    Prepared start prepared s.before ∧ Performed s.trap prepared t s.action

theorem executed {s : Script} {t : World} (ok : run s = some t) : Executed s t := by
  obtain ⟨start,first,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨prepared,second,ok⟩ := Assign.bind_some_iff.mp ok
  exact ⟨_,_,fill_iff.mp first,prepare_iff.mp second,performed ok⟩

def element : Key → Objects.Value
  | .string s => .primitive (.text s)
  | .symbol i => .symbol i

def visible (t : World) := t.extra.map Prod.fst

def check (p : Program) :=
  match run p.script with
  | some t => decide (visible t = p.expected)
  | none => false

def Verified (p : Program) :=
  ∃ t, Executed p.script t ∧ visible t = p.expected ∧
    (visible t).map element = p.expected.map element

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next t eq =>
    have same := of_decide_eq_true ok
    exact ⟨t,executed eq,same,congrArg (List.map element) same⟩
  next => cases ok

end JsProof.Test262.ProxyKeyOrder
