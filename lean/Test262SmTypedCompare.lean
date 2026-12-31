import Test262SmTypedCompareRead
import Test262SmTypedCompareSort

/-!
Traverse both original argument arrays with the Array iterator, preserving native error allocation order. The trailing call provides the independent omitted-argument path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedCompare
open Objects
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight)
open SmClassEnvironments (throws)
open SmSuperSpread (number)
open SmTypedLoop (Literal Visits Completed drain)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (target targetId callbackId firstId secondId)
open TypedArrayBrands (enter comparatorOK)
open TypedSortGate (entry)
open TypedArrays.Order (Query Allowed Access compareAll InOrder)

def Step (bad : Bool) (e : Expr) (h t : World) :=
  Complete (some e) (result bad) ∧
  env.callable e.value = e.callable ∧
  (e = .proxy → ProxyCreate.Creates (ProxyCreate.start .plain) cloak (.ok hidden) ∧
    hidden.2.shape hidden.1 = some .constructor ∧
    ProxyCreate.Shape.constructor.canCall = env.callable e.value) ∧
  (if bad then Checked .typeError h t else t = h)

def permitted (bad : Bool) (x : Expr) := decide ((!accepts (some x)) = bad)

theorem iterations {bad xs h} (ready : Ready h) : xs.all (permitted bad) = true ↔
    ∃ t, Visits (Step bad) xs h t ∧ Ready t := by
  induction xs generalizing h with
  | nil => exact ⟨fun _ => ⟨h,.done,ready⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,permitted,complete_iff]
    constructor
    · rintro ⟨ok,rest⟩
      have after : Ready (if bad then next .typeError h else h) := by
        split
        · exact ready.after _
        · exact ready
      obtain ⟨k,visits,safe⟩ := (ih after).mp rest
      refine ⟨_,.more ⟨ok,(capability x).1,?_,?_⟩ visits,safe⟩
      · rintro rfl; exact proxy_created
      · split
        · exact ready.checked _
        · rfl
    · rintro ⟨k,visits,safe⟩
      cases visits with
      | @more _ _ u _ _ head tail =>
        have after : Ready u := by
          have hh := head.2.2.2
          split at hh
          · rw [hh.exactHeap];exact ready.after _
          · rw [hh]; exact ready
        exact ⟨head.1,(ih after).mpr ⟨_,tail,safe⟩⟩

def usable (bad : Bool) (xs : List Expr) :=
  decide (drain (xs.map Expr.value) = some ()) && xs.all (permitted bad)

def Loop (bad : Bool) (xs : List Expr) (h t : World) :=
  Completed Expr.value (Step bad) xs h t ∧ Ready t

theorem usable_iff {bad xs h} (ready : Ready h) :
    usable bad xs = true ↔ ∃ t, Loop bad xs h t := by
  rw [usable,Bool.and_eq_true,decide_eq_true_eq,SmTypedLoop.drain_iff,iterations ready]
  constructor
  · rintro ⟨literal,t,acts,after⟩
    exact ⟨t,SmTypedLoop.completed_iff.mpr ⟨literal,acts⟩,after⟩
  · rintro ⟨t,loop,after⟩
    obtain ⟨literal,visits⟩ := SmTypedLoop.completed_iff.mp loop
    exact ⟨literal,t,visits,after⟩

theorem fresh {xs h t} (r : Visits (Step true) xs h t) :
    t.nodes.length = h.nodes.length + xs.length := by
  induction r with
  | done => rfl
  | more a _ ih =>
    have caught : Checked .typeError _ _ := a.2.2.2
    rw [ih,caught.effects.1,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

theorem same {xs h t} (r : Visits (Step false) xs h t) : t = h := by
  induction r with
  | done => rfl
  | more a _ ih => exact ih.trans a.2.2.2

def approved (p : Program) := decide (p.size = 0) &&
  usable true p.failing && usable false p.passing

def Runs (p : Program) := p.size = 0 ∧ SmTypedHook.Begun p.size ∧
  ∃ h t, Loop true p.failing HarnessSelf.initial h ∧ Loop false p.passing h t ∧
    Complete none (.normal target)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    usable_iff SmIntrinsicError.initial]
  constructor
  · rintro ⟨⟨eq,h,a⟩,ok⟩
    obtain ⟨t,b⟩ := (usable_iff a.2).mp ok
    exact ⟨eq,SmTypedHook.begun (by rw [eq]; decide),_,_,a,b,completed none⟩
  · rintro ⟨eq,_,h,t,a,b,_⟩
    exact ⟨⟨eq,h,a⟩,(usable_iff a.2).mpr ⟨t,b⟩⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedCompare
