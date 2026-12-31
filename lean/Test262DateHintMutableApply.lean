import Test262DateHintMutableHints

/-! Receiver checks happen before hint recognition. Calls through the
captured function load Function.prototype.call. Later direct calls
resolve the nonwritable symbol on Date.prototype with the Date as this. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)
open DateHintRealm (realm)
open IntrinsicOwn (Reads)

inductive Site where
  | borrowed (primitive : Option Datum)
  | direct
  deriving Lean.ToExpr

def self (s : State) : Site → V
  | .borrowed (some x) => .primitive x
  | _ => .object s.receiver

def available (s : State) : Site → Bool
  | .borrowed _ => decide (s.heap.node 9 = some named) &&
      required s.heap 3 (key "call") (.object 4)
  | .direct => (required s.heap 10 (key "toPrimitive") (.symbol symbol) &&
      decide (s.heap.node s.receiver = some (DateRealm.plain realm))) &&
      required s.heap 1 (.symbol symbol) (.object 9)

inductive Loaded (s : State) : Site → Prop where
  | borrowed : DateHintRealm.Loaded s.heap → Loaded s (.borrowed arg)
  | direct : DateHintRealm.Bound (empty s) s.receiver → Loaded s .direct

theorem loaded {s site} (ok : available s site = true) : Loaded s site := by
  cases site with
  | borrowed =>
    obtain ⟨named,lookup⟩ := Bool.and_eq_true_iff.mp ok
    have node := of_decide_eq_true named
    obtain ⟨o,found,rest⟩ := Assign.bind_some_iff.mp (of_decide_eq_true lookup)
    obtain ⟨d,descriptor,rest⟩ := Assign.bind_some_iff.mp rest
    cases d <;> cases rest
    exact .borrowed ⟨rfl,fun call => ⟨_,Search.parent node rfl rfl
      (.own found descriptor),.data⟩⟩
  | direct =>
    obtain ⟨both,prop⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨sym,node⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨o,found,rest⟩ := Assign.bind_some_iff.mp (of_decide_eq_true prop)
    obtain ⟨d,descriptor,rest⟩ := Assign.bind_some_iff.mp rest
    cases d <;> cases rest
    exact .direct ⟨requiredRead sym,rfl,fun _ =>
      ⟨_,Search.parent (of_decide_eq_true node) rfl rfl (.own found descriptor),.data⟩⟩

def answer (s : State) : Option Datum → Objects.Completion V → Option State
  | some y,.normal (.primitive x) =>
    if same x y then some s else none
  | none,.typeError =>
    if DateHintRealm.constructorPresent s.heap then some (s.fresh (DateRealm.errorObject realm))
    else none
  | _,_ => none

inductive Answered (s : State) : Option Datum → Objects.Completion V → State → Prop where
  | same : Harness.Returns (some true) x y → Answered s (some y) (.normal (.primitive x)) s
  | error {t : State} : (∀ slots, ∃ w, DateRealm.Caught realm ⟨s.heap,slots⟩ w ∧ w.heap = t.heap) →
      t = s.fresh (DateRealm.errorObject realm) → Answered s none .typeError t

theorem answered {s k v t} (ok : answer s k v = some t) : Answered s k v t := by
  cases k <;> cases v <;> try cases ok
  · rw [answer] at ok
    split at ok
    · next valid =>
      cases ok
      refine .error (fun slots => ?_) rfl
      let w : World Unit := ⟨s.heap,slots⟩
      obtain ⟨fresh,node,slot,pres⟩ := w.pushed (DateRealm.errorObject realm) none
      have old := of_decide_eq_true valid
      have found := (pres.2 _ _ old).1
      exact ⟨_,⟨_,rfl,fresh,node,slot,fun _ =>
        ⟨_,Search.parent node rfl rfl (.own found (Object.own_put _ _ _)),.data⟩⟩,rfl⟩
    · cases ok
  · rename_i x
    cases x <;> try cases ok
    rw [answer] at ok
    split at ok
    · next good => cases ok; exact .same (sameResult good)
    · cases ok

structure Row where
  site : Site
  hint : Hint
  expect : Option Datum
  deriving Lean.ToExpr

def invoke (s : State) (r : Row) : Option State := do
  guard (available s r.site)
  let (x,m) ← argument s r.hint
  let (out,h) ← ToPrimitive.run (functions m) m.heap (self s r.site) x
  answer {m with heap:=h} r.expect out

def Invoked (s : State) (r : Row) (t : State) :=
  Loaded s r.site ∧ ∃ x m out h, Argument s r.hint x m ∧
    ToPrimitive.Steps (functions m) m.heap x (self s r.site) (out,h) ∧
    Answered {m with heap:=h} r.expect out t

theorem invoked {s r t} (ok : invoke s r = some t) : Invoked s r t := by
  obtain ⟨_,yes,h⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,m⟩,arg,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨out,k⟩,ret,h⟩ := Assign.bind_some_iff.mp h
  exact ⟨loaded (guarded yes),x,m,out,k,evaluated arg,ToPrimitive.run_iff.mp ret,answered h⟩

end JsProof.Test262.DateHintMutable
