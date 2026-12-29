import Test262IteratorProxyCounterCalls

/-! Lookup, validation, iterator record capture and execution all
use the same receiver. An optional assertion observes the returned
value. The array join always reads the final heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProxyCounter
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory data required expose)
open IteratorInputs (callback operation)
open IteratorTrap (Graph)
open IteratorPlan (Method)
open Iteration.ProxyGuard (enter Entered)
open Iteration.ProxyEager (drive Reaches)

structure Program where
  initial : Nat
  limit : Nat
  method : Method
  body : IteratorEager.FunctionBody
  observe : Option Datum
  sep : Text
  expected : Text
  deriving Repr, Lean.ToExpr

def Program.arg (p : Program) : V :=
  match p.method with
  | .toArray => .undef
  | _ => .object callback

def Program.ctx (p : Program) (g : Graph) := context g p.limit p.body

def run (p : Program) (g : Graph) (h : Memory) : Option IteratorTrace.Response := do
  let (.normal (.object fn),t) ← Iteration.ProxyGuard.read (proxy g) (p.ctx g)
    g.proxy h (key p.method.label) | none
  guard (decide (fn = p.method.id))
  let (.normal (_,r),u) ← enter (proxy g) (p.ctx g) .fixed (required p.method) t p.arg g.proxy
    | none
  let op ← operation none p.method p.arg
  let finished ← drive (proxy g) (p.ctx g).hooks r u ⟨op,0⟩ (p.limit+1)
  return expose finished

def Executed (p : Program) (g : Graph) (h : Memory) (out : IteratorTrace.Response) :=
  ∃ t limit r u op n finished,
    Iteration.ProxyGuard.read (proxy g) (p.ctx g) g.proxy h (key p.method.label) =
      some (.normal (.object p.method.id),t) ∧
    Entered (proxy g) (p.ctx g) .fixed (required p.method) t p.arg g.proxy
      (.normal (limit,r),u) ∧
    operation none p.method p.arg = some op ∧ n ≤ p.limit+1 ∧
    Reaches (proxy g) (p.ctx g).hooks r u ⟨op,0⟩ n finished ∧ expose finished = out

theorem executed {p g h out} (ok : run p g h = some out) : Executed p g h out := by
  obtain ⟨result,found,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next eq =>
    cases eq
    obtain ⟨_,tested,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨record,entered,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next eq =>
      cases eq
      rw [of_decide_eq_true (guarded tested)] at found
      obtain ⟨op,chosen,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨finished,ran,eq⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨n,fits,reached⟩ := Iteration.ProxyEager.drive_iff.mp ran
      exact ⟨_,_,_,_,op,n,finished,found,Iteration.ProxyGuard.enter_iff.mp entered,chosen,
        fits,reached,Option.some.inj eq⟩
    · cases rest
  · cases rest

def observe (wanted : Option Datum) (v : V) : Bool :=
  wanted.all fun d => Properties.same v (.primitive d)

def inspect (p : Program) (g : Graph) (t : Memory) : Option Text := do
  let xs ← IteratorStream.readArray t g.relay.log
  let words ← xs.mapM IteratorEager.toText
  let text := ArrayJoin.render p.sep 0 [] words
  guard (decide (text.length ≤ 9007199254740991))
  return text

def compare (p : Program) : Option Unit := do
  let (g,h) ← setup p.initial
  let (.normal v,t) ← run p g h | none
  guard (!(data t).invalid)
  guard (observe p.observe v)
  guard (decide (inspect p g t = some p.expected))

def check (p : Program) := (compare p).isSome

def Verified (p : Program) :=
  ∃ g h v t xs words, Prepared p.initial g h ∧ Executed p g h (.normal v,t) ∧
    (data t).invalid = false ∧ (∀ d, p.observe = some d → v = .primitive d) ∧
    IteratorStream.readArray t g.relay.log = some xs ∧ xs.mapM IteratorEager.toText = some words ∧
    ArrayJoin.render p.sep 0 [] words = p.expected ∧ p.expected.length ≤ 9007199254740991

private theorem present {q : Option Unit} (ok : q.isSome = true) : q = some () := by
  cases q with
  | none => cases ok
  | some v => cases v; rfl

theorem verified {p} (ok : check p = true) : Verified p := by
  have ran : compare p = some () := present ok
  unfold compare at ran
  obtain ⟨⟨g,h⟩,created,rest⟩ := Assign.bind_some_iff.mp ran
  obtain ⟨⟨tag,t⟩,finished,rest⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | normal v =>
    obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,observed,rest⟩ := Assign.bind_some_iff.mp rest
    have joined := of_decide_eq_true (guarded rest)
    obtain ⟨xs,values,tail⟩ := Assign.bind_some_iff.mp joined
    obtain ⟨words,cast,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨_,bounded,eq⟩ := Assign.bind_some_iff.mp tail
    have clean := guarded valid
    rw [Bool.not_eq_true'] at clean
    refine ⟨g,h,v,t,xs,words,prepared created,executed finished,clean,?_,values,cast,
      Option.some.inj eq,?_⟩
    · intro d decl
      have yes := guarded observed
      rw [observe,decl] at yes
      exact (Properties.same_iff _ _).mp yes
    · rw [← Option.some.inj eq]
      exact of_decide_eq_true (guarded bounded)
  | _ => cases rest

end JsProof.Test262.IteratorProxyCounter
