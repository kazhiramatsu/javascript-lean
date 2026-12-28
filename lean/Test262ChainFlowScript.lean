import Test262ChainFlowLaws

/-!
All probes must complete normally. Their expected literals are retained from the assertions and separately compared with the returned primitive values. The trace checks call receivers, argument lists and the order and absence of nested key evaluations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainFlow
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

deriving instance DecidableEq for Event

inductive Setup where
  | receiver (value : Nat)
  | computed (k left right : Nat)
  | nested (value : Nat)
  | absent
  | counter (start : Nat)
  deriving Lean.ToExpr

def Setup.prepare : Setup → Option World
  | .receiver n => some (receiverHeap (num n))
  | .computed k left right => computedHeap k left right
  | .nested n => some (nestedHeap (num n))
  | .absent => some absentHeap
  | .counter n => some (skippedHeap n)

/-- Newest event first. The inner optional read is evaluated twice,
and never evaluated under the undefined outer base. A call event
records the argument passed to [[Call]], before sloppy this substitution. -/
def Setup.events : Setup → List Event
  | .receiver _ => List.replicate 6 (.call 3 (.object 5) [])
  | .computed .. => [.computed "e", .computed "b"]
  | .nested _ => [.call 4 .undef []]
  | .absent | .counter _ => []

structure Query where
  base : Base
  links : List Part
  expected : Option Datum
  deriving Lean.ToExpr

structure Program where
  setup : Setup
  probes : List Query
  deriving Lean.ToExpr

def agrees : Option Datum → V → Bool
  | none,_ => true
  | some d,v => decide (v = .primitive d)

def query (h : World) (q : Query) : Option World := do
  let v ← q.base.value h
  let (.normal actual,t) ← run ops h (.value v) q.links | none
  guard (agrees q.expected actual = true)
  pure t

def Checked (h : World) (q : Query) (t : World) : Prop :=
  ∃ v actual, q.base.value h = some v ∧ Runs ops h (.value v) q.links (.normal actual,t) ∧
    agrees q.expected actual = true

theorem query_iff {h q t} : query h q = some t ↔ Checked h q t := by
  constructor
  · intro ok
    obtain ⟨v,resolve,ok⟩ := unpack ok
    obtain ⟨⟨result,u⟩,evaluated,ok⟩ := unpack ok
    cases result with
    | typeError | throwValue => cases ok
    | normal actual =>
      obtain ⟨_,compare,done⟩ := unpack ok
      cases done
      exact ⟨v,actual,resolve,run_iff.mp evaluated,allowed compare⟩
  · rintro ⟨v,actual,resolve,history,ok⟩
    exact repack resolve (repack (run_iff.mpr history) (repack (permit ok) rfl))

def execute (h : World) : List Query → Option World
  | [] => some h
  | q::qs => do execute (← query h q) qs

inductive Series : World → List Query → World → Prop where
  | nil : Series h [] h
  | cons (one : Checked h q t) (rest : Series t qs u) : Series h (q::qs) u

theorem execute_iff {h qs t} : execute h qs = some t ↔ Series h qs t := by
  induction qs generalizing h t with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro ok; cases ok; rfl
  | cons q qs ih =>
    constructor
    · intro ok
      obtain ⟨u,one,rest⟩ := unpack ok
      exact .cons (query_iff.mp one) (ih.mp rest)
    · intro s
      cases s with
      | cons one rest => exact repack (query_iff.mpr one) (ih.mpr rest)

def check (p : Program) : Bool :=
  match p.setup.prepare.bind (fun h => execute h p.probes) with
  | some t => decide (t.extra.events = p.setup.events)
  | none => false

/-- Script strictness cannot change these results. Member calls receive
an object, and the only unqualified function does not inspect this. -/
def Effects (_strict : Bool) (p : Program) : Prop :=
  ∃ h t, p.setup.prepare = some h ∧ Series h p.probes t ∧ t.extra.events = p.setup.events

theorem check_iff (strict : Bool) (p : Program) : check p = true ↔ Effects strict p := by
  constructor
  · intro ok
    unfold check at ok
    cases done : p.setup.prepare.bind (fun h => execute h p.probes) with
    | none => rw [done] at ok; cases ok
    | some t =>
      rw [done] at ok
      obtain ⟨h,init,rest⟩ := unpack done
      exact ⟨h,t,init,execute_iff.mp rest,of_decide_eq_true ok⟩
  · rintro ⟨h,t,init,history,trace⟩
    have done : p.setup.prepare.bind (fun h => execute h p.probes) = some t :=
      repack init (execute_iff.mpr history)
    rw [check,done]
    exact decide_eq_true trace

theorem no_effects {strict p n} (ok : Effects strict p) (kind : p.setup = .counter n) :
    ∃ t, Series (skippedHeap n) p.probes t ∧ t.extra.events = [] := by
  obtain ⟨_,t,init,runs,trace⟩ := ok
  rw [kind] at init trace
  cases init
  exact ⟨t,runs,trace⟩

end JsProof.Test262.ChainFlow
