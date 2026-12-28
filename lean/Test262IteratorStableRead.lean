import Test262IteratorStableHelpers

/-!
Only a recognised predicate may be passed directly. A collector
instead supplies the operation, callback and (for folds) the seed.
The two operand contexts of SameValue are distinct. A filter result
passed directly to compareArray is not numerically converted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat site name)
open Assign (lengthKey indexKey)

inductive Expected where
  | scalar (toNumber : Bool) (d : Datum)
  | filtered (numbers : Bool) (ds : List Datum)
  | captured (ds : List Datum)
  deriving Repr, Lean.ToExpr

structure Query where
  view : Name
  method : Method
  fn : Handler
  expected : Expected
  deriving Repr, Lean.ToExpr

def Query.isArray (q : Query) :=
  match q.expected with
  | .scalar _ _ => false
  | _ => true

abbrev Piece := Part Handler Query
abbrev Script := Module Handler Query

namespace Read

def direct : Reader (Name × Method × Handler) := fun t => do
  let (s,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
  let m ← IteratorResizeCallback.Read.method s
  let (v,t) ← name (← take [.dot,.word "call",.lp] t)
  let (x,t) ← word (← take [.comma] t)
  let f ← Handler.read x
  guard f.wrapper.isNone
  return ((v,m,f),← take [.rp] t)

def comparison : Reader Query := fun t => do
  let conversion := take [.word "ToNumbers",.lp] t
  if let some ((n,m,f),t) := direct (conversion.getD t) then
    guard (m = .filter)
    let t ← if conversion.isSome then take [.rp] t else some t
    let (xs,t) ← IteratorResizeCallback.Read.items 9 (← take [.comma,.lb] t)
    return (⟨n,m,f,.filtered conversion.isSome xs⟩,← take [.rp,.semi] t)
  let (x,t) ← word t
  let f ← Handler.read x
  let m ← f.wrapper
  let (n,t) ← name (← take [.lp] t)
  let (xs,t) ← IteratorResizeCallback.Read.items 9 (← take [.rp,.comma,.lb] t)
  return (⟨n,m,f,.captured xs⟩,← take [.rp,.semi] t)

def query : Reader Query := fun t => do
  if let some t := IteratorResizeCallback.Read.compare t then
    return ← comparison t
  if let some t := IteratorResizeCallback.Read.same t then
    let conversion := take [.word "Number",.lp] t
    let ((n,m,f),t) ← direct (conversion.getD t)
    guard (m = .find ∨ m = .findLast ∨ m = .findIndex ∨ m = .findLastIndex)
    let t ← if conversion.isSome then take [.rp] t else some t
    let (d,t) ← datum (← take [.comma] t)
    return (⟨n,m,f,.scalar conversion.isSome d⟩,← take [.rp,.semi] t)
  let t ← take [.word "assert",.lp] t
  let neg := take [.bang] t
  let ((n,m,f),t) ← direct (neg.getD t)
  guard (m = .every ∨ m = .someOf)
  return (⟨n,m,f,.scalar false (.flag neg.isNone)⟩,← take [.rp,.semi] t)

end Read

def grammar : Grammar Handler Query := ⟨Read.definition,Read.query⟩
def read := grammar.read
def parse := grammar.parse

def distinct : List Handler → Bool
  | [] => true
  | f::rest => !rest.any (fun g => decide (f = g)) && distinct rest

theorem bound_iff {f : Handler} {fs : List Handler} :
    fs.any (fun g => decide (f = g)) = true ↔ f ∈ fs := by
  induction fs with
  | nil =>
    constructor
    · intro h;cases h
    · intro h;cases h
  | cons g rest ih =>
    change (decide (f = g) || rest.any (fun h => decide (f = h))) = true ↔ _
    rw [Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (rfl|mem)
      · exact .head _
      · exact .tail _ mem
    · intro mem
      cases mem with
      | head => exact .inl rfl
      | tail _ m => exact .inr m

theorem distinct_nodup {ds : List Handler} (ok : distinct ds = true) : ds.Nodup := by
  induction ds with
  | nil => exact List.nodup_nil
  | cons f fs ih =>
    rw [distinct,Bool.and_eq_true,Bool.not_eq_true'] at ok
    refine List.nodup_cons.mpr ⟨?_,ih ok.2⟩
    intro mem
    have visited : fs.any (fun g => decide (f = g)) = true :=
      bound_iff.mpr mem
    rw [ok.1] at visited
    cases visited
end JsProof.Test262.IteratorStable
