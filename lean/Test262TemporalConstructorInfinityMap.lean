import Test262TemporalConstructorInfinityOrder
import Test262Reflexivity

/-!
A finite projection checks the callback and iterator protocols independently of the captured numbers. Every closure is called, even those whose observer will never be converted. Only the third factory in the two calendar-bearing shapes produces a primitive.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}
open Objects.Iteration
open TemporalConstructorEvents (Captures indexed)

/-- Closure identities 5 through 14 are reserved in this projection.
The log has handle 4. There is no claim about absolute heap addresses. -/
def cal (f : Family) := decide (f = .monthDay ∨ f = .yearMonth)

def factory (calendar : Bool) (i : Nat) :=
  GeneratorMeta.fn 0 "" (if calendar && i == 2 then 0 else 1)

def init (calendar : Bool) (n : Nat) : Heap Captures :=
  let closures := (List.range 10).map (factory calendar)
  let table := (List.range n).map fun i => some (Objects.Value.object (5+i))
  ⟨[{},Arrays.build (some 0) 0 [],GeneratorMeta.fn 0 "" 1,
    Arrays.build (some 1) n table, Arrays.build (some 1) 0 []] ++ closures,[]⟩

def isoValue : V := .primitive (.text (ascii "iso8601"))

def invoke (calendar : Bool) (h : Heap Captures) :
    ArrayCallback.Invocation → Option (Outcome Captures V)
  | ⟨.object 2,.primitive .undef,[.object fn,j,.object 3]⟩ => do
    let index := fn - 5
    guard (5 ≤ fn ∧ fn < 15 ∧ j = ArrayFrom.index index)
    guard (decide (h.node fn = some (factory calendar index)))
    let (out,t) := if calendar && index == 2 then (isoValue,h)
      else let (i,u) := h.allocate TemporalObserved.wrap; (Objects.Value.object i,u)
    return (.normal out,{t with extra := (fn,j,out)::h.extra})
  | _ => none

def ops (calendar : Bool) : ArrayCallback.Ops Captures where
  base := ArrayCallback.Dense.base (fun _ _ _ h => (.typeError,h))
  callable h v := decide (v = .object 2 ∧ h.node 2 = some (GeneratorMeta.fn 0 "" 1))
  invoke := invoke calendar
  allocate h _ n := ArrayFrom.arrayTarget 1 h (some n)
  create := ArrayFrom.arrayDefine

def request : ArrayCallback.Request := ⟨.map,.object 3,.object 2,none⟩

def produced (calendar : Bool) (i : Nat) : V :=
  if calendar && i == 2 then isoValue
  else .object (16+i-(if calendar && 2 < i then 1 else 0))

def trace (calendar : Bool) (n : Nat) : Captures :=
  (List.range n).map fun i => (5+i,ArrayFrom.index i,produced calendar i)

def output (calendar : Bool) (n : Nat) := (trace calendar n).map fun x => x.2.2

def mapped (calendar : Bool) (n : Nat) : Option (Heap Captures) := do
  let (.normal (.object 15),t) ← ArrayCallback.invoke (ops calendar) (init calendar n) request 11
    | none
  guard (decide (t.extra.reverse = trace calendar n))
  return t

def Mapped (calendar : Bool) (n : Nat) (t : Heap Captures) :=
  (∃ trail, ArrayCallback.Executes (ops calendar) (init calendar n) request trail ∧
    trail.result = .normal (.object 15) ∧ trail.heap = t) ∧ t.extra.reverse = trace calendar n

theorem mapped_ok {b t} (ok : mapped b n = some t) : Mapped b n t := by
  obtain ⟨⟨v,h⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨trail,steps,_,out⟩ := ArrayCallback.invoke_iff.mp step
  split at rest
  next u eq =>
    cases eq
    obtain ⟨_,yes,same⟩ := Assign.bind_some_iff.mp rest
    cases same
    exact ⟨⟨trail,steps,congrArg Prod.fst out,congrArg Prod.snd out⟩,
      of_decide_eq_true (Resolution.guard_true yes)⟩
  next => cases rest

def spread (calendar : Bool) (n : Nat) : Option Unit := do
  let h ← mapped calendar n
  let (vs,_) ← Indexed.collect indexed 11 (Indexed.start h 15 .value)
  guard (decide (vs = output calendar n))

def Spread (calendar : Bool) (n : Nat) :=
  ∃ h t, Mapped calendar n h ∧
    Indexed.Collected indexed (Indexed.start h 15 .value) (output calendar n) t

theorem spread_ok {b u} (ok : spread b n = some u) : Spread b n := by
  obtain ⟨h,built,step⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨vs,t⟩,collected,checked⟩ := Assign.bind_some_iff.mp step
  have eq : vs = output b n := of_decide_eq_true (Resolution.guard_true checked)
  rw [eq] at collected
  exact ⟨h,t,mapped_ok built,(Indexed.collect_iff.mp collected).1⟩

end JsProof.Test262.TemporalConstructorInfinity
