import Test262IteratorTraceInvoke

/-!
Evaluate a source and then its calls from left to right. The receiver
of the next call is the preceding return value. An abrupt result omits
every remaining call, including their argument evaluations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorTrace
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open IteratorPlan (Binding)
open Iteration (Record)

def fresh (h : Memory) (cls : String) (pair : Bool) : Option (ObjectId × Memory) := do
  let ctor ← (data h).classes.lookup cls
  if pair then
    let a ← Arrays.literal (some arrayProto)
      [some (.primitive (.number (.ofNat 1))),some (.primitive (.number (.ofNat 2)))]
    let (_,t) := h.allocate a
    instanceOf t ctor
  else instanceOf h ctor

def initialValue (h : Memory) : Source → Option (V × Memory)
  | .constant v => some (.primitive v,h)
  | .localVar x => do return (← localValue h x,h)
  | .fresh cls pair => do
    let (id,t) ← fresh h cls pair
    return (.object id,t)

def applyCall (h : Memory) (i : ObjectId) : Call → Option Response
  | .request q => request h i q
  | .invoke m arg => invoke h i m arg

def chain (entry : Response) : List Call → Option Response
  | [] => some entry
  | a::more =>
    match entry with
    | (.typeError,h) => some (.typeError,h)
    | (.throwValue e,h) => some (.throwValue e,h)
    | (.normal (.object i),h) => do
      let out ← applyCall h i a
      guard (!(data out.2).invalid)
      chain out more
    | _ => none

inductive Chained : Response → List Call → Response → Prop where
  | done : Chained entry [] entry
  | typeError : Chained (.typeError,h) (a::more) (.typeError,h)
  | thrown : Chained (.throwValue e,h) (a::more) (.throwValue e,h)
  | step (run : applyCall h i a = some out) (valid : (data out.2).invalid = false)
      (next : Chained out more z) : Chained (.normal (.object i),h) (a::more) z

theorem Chained.run {entry xs out} (ok : Chained entry xs out) : chain entry xs = some out := by
  induction ok with
  | done | typeError | thrown => rfl
  | step first valid _ ih =>
    rw [chain]
    refine repack first ?_
    rw [valid]
    exact ih

theorem false_of_guard {b : Bool} {v : Unit}
    (ok : (guard (!b) : Option Unit) = some v) : b = false := by
  have yes := guarded ok
  cases b with
  | false => rfl
  | true => cases yes

theorem chain_iff {entry xs out} : chain entry xs = some out ↔ Chained entry xs out := by
  refine ⟨?_,Chained.run⟩
  induction xs generalizing entry with
  | nil => intro ok; cases ok;exact .done
  | cons a more ih =>
    obtain ⟨exit,h⟩ := entry
    cases exit with
    | typeError => intro ok; cases ok;exact .typeError
    | throwValue => intro ok; cases ok;exact .thrown
    | normal v =>
      cases v with
      | object i =>
        intro ok
        obtain ⟨z,first,rest⟩ := unpack ok
        obtain ⟨_,valid,next⟩ := unpack rest
        exact .step first (false_of_guard valid) (ih next)
      | _ => intro bad; cases bad

def evaluate (h : Memory) (expr : Expression) : Option Response := do
  let (v,t) ← initialValue h expr.base
  chain (.normal v,t) expr.calls

def Evaluated (h : Memory) (expr : Expression) (out : Response) :=
  ∃ v t, initialValue h expr.base = some (v,t) ∧ Chained (.normal v,t) expr.calls out

theorem eval_iff {h e out} : evaluate h e = some out ↔ Evaluated h e out := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,base,rest⟩ := unpack ok
    exact ⟨v,t,base,chain_iff.mp rest⟩
  · rintro ⟨_,_,base,ran⟩
    exact repack base ran.run

theorem Evaluated.valid {h e out} (ok : Evaluated h e out) (nonempty : e.calls ≠ []) :
    (data out.2).invalid = false := by
  obtain ⟨v,t,_,calls⟩ := ok
  have preserve : ∀ {start xs z}, Chained start xs z → (data start.2).invalid = false →
      (data z.2).invalid = false := by
    intro _ _ _ chain
    induction chain with
    | done | typeError | thrown => exact fun h => h
    | step _ valid _ ih => exact fun _ => ih valid
  cases eq : e.calls with
  | nil => exact False.elim (nonempty eq)
  | cons =>
    rw [eq] at calls
    cases calls with
    | step _ valid rest => exact preserve rest valid
end JsProof.Test262.IteratorTrace
