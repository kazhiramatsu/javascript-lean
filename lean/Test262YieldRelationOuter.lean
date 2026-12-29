import Test262YieldRelationInner

/-!
The outer continuation owns an ordinary variable binding. Its
write happens after resumption. A simple yield gets the supplied
next value. A delegated one receives the final value of the inner
iterator after forwarding that argument to its captured next.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldRelation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow Receipt)
open GeneratorPause (Stage)
open BoxedBrand (World)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)

inductive Name where
  | hit | miss
  deriving Lean.ToExpr, Repr, DecidableEq

def Name.text : Name → Text
  | .hit => ascii "hit"
  | .miss => ascii "miss"

structure Operand where
  delegated : Bool
  name : Name
  deriving Repr, Lean.ToExpr

structure StoreData where
  strict : Bool
  owner : ObjectId
  outer : ObjectId
  heap : World
  value : V := .undef
  saved : Option Waiting := none
  forwards : List (List V) := []

inductive Op where
  | lookup (k : Name)
  | suspend (star : Bool) (v : V)
  | after (star : Bool) (sent : V)
  | write (v : V)

def create (s : StoreData) (v : V) (done : Bool) :=
  let (i,h) := answer s.heap v done
  (i,{s with heap:=h})

def effect (s : StoreData) : Op → Option (V × StoreData)
  | .lookup k => do return (flag (← has s.heap s.owner k.text),s)
  | .suspend false v => do
    guard s.saved.isNone
    let (i,t) := create s v false
    return (.object i,t)
  | .suspend true (.primitive (.flag b)) => do
    guard s.saved.isNone
    let inner ← acquire s.strict s.heap b
    let (i,paused) ← start inner
    return (.object i,{s with heap:=paused.delegate.cursor.store,saved:=some paused})
  | .after false sent => do
    guard s.saved.isNone
    return (sent,s)
  | .after true sent => do
    let w ← s.saved
    let (v,u) ← finish w sent
    return (v,{s with
      heap:=u.cursor.store
      saved:=none
      forwards:=List.append s.forwards [u.calls]})
  | .write v => some (v,{s with value:=v})
  | _ => none

def resume (star : Bool) (tail : Flow Op) (q : YieldDelegate.Request) : Flow Op :=
  match q.method with
  | .next => .perform (.after star q.value) fun v => .perform (.write v) fun _ => tail
  | _ => .stop (GeneratorControl.injected q)

def compile : List Operand → Flow Op
  | [] => .stop .normal
  | x::xs =>
    .perform (.lookup x.name) fun b =>
      .perform (.suspend x.delegated b) fun result =>
        .pause result (resume x.delegated (compile xs))

abbrev State := GeneratorPause.State Op StoreData

def initial (strict inherited : Bool) (xs : List Operand) : Option State := do
  let (owner,h) ← object inherited base
  let (i,t) := h.allocate {prototype:=some outerProto}
  return ⟨.start (compile xs),⟨strict,owner,i,t,.undef,none,[]⟩⟩

def next (s : State) (arg : V) : Option (Nat × State) := do
  guard (decide (get s.store.heap s.store.outer (key "next") = some (.object nextFn)))
  let (.normal i,t) ← GeneratorPause.invoke effect create s arg | none
  return (i,t)

def Next (s : State) (arg : V) (i : Nat) (t : State) :=
  get s.store.heap s.store.outer (key "next") = some (.object nextFn) ∧
  Generator.Resumed (GeneratorPause.ops effect create arg s.store.outer)
    s () (.object s.store.outer) (.normal i,t)

theorem sent {s arg i t} (ok : next s arg = some (i,t)) : Next s arg i t := by
  obtain ⟨_,check,rest⟩ := unpack ok
  obtain ⟨⟨r,u⟩,step,done⟩ := unpack rest
  cases r with
  | normal =>
    cases done
    exact ⟨of_decide_eq_true (guarded check),(GeneratorPause.resumed_iff _).mpr (GeneratorPause.observed_iff.mp step)⟩
  | _ => cases done

theorem postponed {s x v id t} (ok : effect s (.suspend x v) = some (id,t)) :
    t.value = s.value := by
  cases x with
  | false => obtain ⟨_,_,eq⟩ := unpack ok;cases eq;rfl
  | true =>
    cases v with
    | primitive d =>
      cases d with
      | flag =>
        obtain ⟨_,_,rest⟩ := unpack ok
        obtain ⟨_,_,rest⟩ := unpack rest
        obtain ⟨⟨_,_⟩,_,eq⟩ := unpack rest
        cases eq;rfl
      | _ => cases ok
    | _ => cases ok

theorem replacement {s : StoreData} (alone : s.saved = none) (sent : V) :
    effect s (.after false sent) = some (sent,s) := by
  rw [effect,alone];rfl

theorem delegated {s t : StoreData} {sent v}
    (ok : effect s (.after true sent) = some (v,t)) :
    ∃ w u, s.saved = some w ∧ finish w sent = some (v,u) ∧
      t.heap = u.cursor.store ∧ t.saved = none ∧ t.forwards = s.forwards ++ [u.calls] := by
  obtain ⟨w,saved,rest⟩ := unpack ok
  obtain ⟨⟨_,_⟩,ran,eq⟩ := unpack rest
  cases eq
  exact ⟨w,_,saved,ran,rfl,rfl,rfl⟩

end JsProof.Test262.YieldRelation
