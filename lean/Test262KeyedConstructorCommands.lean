import Test262KeyedConstructorCalls

/-!
Each test allocates the collection through its constructor's prototype.
The auxiliary slots represent a fresh internal table. Record the phase,
actual class and all calls to return. Reject poisoned host callbacks even
if IteratorClose suppressed their completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedConstructor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf)

open Keyed.Constructor (Context Origin End Runs)
open ObjectBox (World)

structure Observation where
  phase : Origin
  exception : ErrorName
  pulls : Nat
  closes : Nat
  count : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

structure State where
  heap : World := KeyedTable.realm
  scope : Option Scope := none
  symbols : Symbols.Pool := []
  count : Nat := 0
  history : List Observation := []

def initial (s : State) (arg : Option Leaf) : Option Memory := do
  let h : Memory := ⟨s.heap.nodes,{symbols := s.symbols,count := s.count}⟩
  match arg with
  | none => return h
  | some x =>
    let (v,t) ← produce h x
    return {t with extra := {t.extra with current := some v}}

def context (b : Brand) (i : ObjectId) : Context := ⟨i,b,Symbols.Constant.iterator.id⟩

def exception (out : End Registers) : Option ErrorName :=
  match out.result with
  | .typeError => some .type
  | .throwValue (.object i) => (out.heap.extra.errors.find? fun v => decide (v.1 = i)).map Prod.snd
  | _ => none

def done (s : State) (out : End Registers) (e : ErrorName) : State :=
  let g := out.heap.extra
  let row : Observation := ⟨out.phase,e,g.pulls,g.closes,g.count⟩
  {s with
    heap := ⟨out.heap.nodes,s.heap.extra⟩
    symbols := g.symbols
    count := g.count
    history := row::s.history}

def agree (count : Nat) : Option Nat → Bool
  | none => true
  | some expected => decide (count = expected)

def observe (s : State) (x : Exercise) (out : End Registers) : Option State := do
  guard (decide (out.heap.extra.invalid = false))
  guard (decide (exception out = some x.expected))
  guard (agree out.heap.extra.count x.count)
  return done s out x.expected

def Observed (s : State) (x : Exercise) (out : End Registers) (t : State) :=
  out.heap.extra.invalid = false ∧ exception out = some x.expected ∧
    (∀ n, x.count = some n → out.heap.extra.count = n) ∧ t = done s out x.expected

def test (s : State) (x : Exercise) : Option State := do
  let scope ← s.scope
  let h ← initial s x.arg
  let (id,t) ← KeyedTable.allocate (restore h).heap [.object scope.source.id] (KeyedTable.ctor x.brand)
  let ctx := context x.brand id
  let out ← Keyed.Constructor.run ctx (hooks ctx scope) 24 ⟨t.nodes,h.extra⟩
    (.start (some scope.source.id))
  observe s x out

def Tested (s : State) (x : Exercise) (t : State) :=
  ∃ scope h id w out,
    s.scope = some scope ∧ initial s x.arg = some h ∧
    KeyedTable.Allocated (restore h).heap (KeyedTable.ctor x.brand) id w ∧
    Runs (context x.brand id) (hooks (context x.brand id) scope)
      ⟨w.nodes,h.extra⟩ (.start (some scope.source.id)) out ∧ Observed s x out t

def run (s : State) : Cmd → Option State
  | .begin plan => do
    guard s.scope.isNone
    let (scope,t) ← build s.heap plan
    return {s with heap := t, scope := some scope}
  | .test x => test s x

def Step (s t : State) : Cmd → Prop
  | .begin plan => s.scope = none ∧
    ∃ scope heap, Built s.heap plan scope heap ∧ t = {s with heap := heap,scope := some scope}
  | .test x => Tested s x t

variable {s t : State} {x : Exercise} {out : End Registers} {cmd : Cmd}

theorem observe_sound (ok : observe s x out = some t) : Observed s x out t := by
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨_,error,ok⟩ := unpack ok
  obtain ⟨_,equal,done⟩ := unpack ok
  cases done
  refine ⟨of_decide_eq_true (guarded valid),of_decide_eq_true (guarded error),?_,rfl⟩
  intro n hit
  rw [hit] at equal
  exact of_decide_eq_true (guarded equal)

theorem test_sound (ok : test s x = some t) : Tested s x t := by
  obtain ⟨_,ready,ok⟩ := unpack ok
  obtain ⟨_,input,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,allocated,ok⟩ := unpack ok
  obtain ⟨_,ran,ok⟩ := unpack ok
  exact ⟨_,_,_,_,_,ready,input,KeyedTable.allocate_iff.mp allocated,
    Keyed.Constructor.run_sound ran,observe_sound ok⟩

theorem step_sound (ok : run s cmd = some t) : Step s t cmd := by
  cases cmd with
  | begin =>
    obtain ⟨_,ready,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,done⟩ := unpack ok
    cases done
    exact ⟨Option.isNone_iff_eq_none.mp (guarded ready),_,_,built made,rfl⟩
  | test => exact test_sound ok

theorem Tested.count {n : Nat} (ok : Tested s x t) (hit : x.count = some n) : t.count = n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,counts,rfl⟩ := ok
  exact counts n hit

theorem Tested.history (ok : Tested s x t) :
    ∃ obs, t.history = obs::s.history ∧ obs.exception = x.expected ∧ obs.count = t.count := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact ⟨_,rfl,rfl,rfl⟩
end JsProof.Test262.KeyedConstructor
