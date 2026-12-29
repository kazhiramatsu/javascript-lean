import Test262TypedOwnInfinityScope
import Test262TypedOwnDetach

/-!
Strict code cannot execute a with statement. This reader and theorem
cover only the original sloppy Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnInfinity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified)
open TypedArraySetup (Request Built Detached)
open TypedArrayStates (Layout)
open KeyedTable.Read (take word Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish increment nat)
open TypedGetter (Small)

open TypedArrays.Static (End)
open TypedArrays.ObjectInput (Constructs evaluate)
open TypedStaticGate.Id (arrayProto src record valueOf)
open TypedInput (request)
open TypedInputCells (State Memory Event Place Stored compatible ops base emit
  unsupported member stored)
open TypedInputHooks (Shape sample literal)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  family : Family
  first : Nat
  written : Nat
  final : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def start : Parts := [.word "let",.word "counter",.eq,.decimal 0,.semi,.word "let",.word "n",
  .eq,.lc,.word "valueOf",.lp,.rp,.lc]

def result (k : Family) : Parts := [.word "return",
  if k = .big then .bigint 9 else .decimal 9,.semi,.rc,.rc,.semi]

def make : Parts := [.word "let",.word "ta",.eq,.word "new",.word "TA",.lp,.lb,.word "n",
  .rb,.rp,.semi]

def scope : Parts := TypedOwnDetach.Read.detach "ta" ++
  [.word "with",.lp,.word "ta",.rp,.lc,.word "Infinity",.semi]

end Read

def parse (t : Tokens) : Option Program := do
  let (k,t) ← TypedOwnDetach.Read.header t
  let t ← increment "counter" (← take Read.start t)
  let (a,t) ← TypedOwnDetach.Read.counter "counter" (← take (Read.result k) t)
  let (b,t) ← TypedOwnDetach.Read.counter "counter" (← take Read.make t)
  let (c,t) ← TypedOwnDetach.Read.counter "counter" (← take Read.scope t)
  let [] ← TypedSpecies.Read.endPass (← take [.rc] t) | none
  return ⟨k,a,b,c⟩

def verify (p : Program) :=
  decide (p.family ≠ .all ∧ p.first = 0 ∧ p.written = 1 ∧ p.final = p.written)

def Observed (p : Program) (e : Element) :=
  ∃ out, Constructed (decide (p.family = .big)) e out ∧
    p.first = count initial.extra ∧ p.written = count out.heap.extra ∧
    DetachedScope e (count out.heap.extra) ∧ p.final = count out.heap.extra

def Passed (p : Program) :=
  (∀ flags : Features, flags.direct = [.passthrough]) ∧
  ∀ half, Visits (Observed p) (p.family.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨k,a,b,c⟩ := of_decide_eq_true ok
  refine ⟨Features.only_passthrough,fun _ => TypedArrayFamily.visits_iff.mpr fun e hit => ?_⟩
  obtain ⟨out,ready⟩ := constructed (member k hit)
  exact ⟨out,ready,a.trans ready.first.symm,b.trans ready.last.symm,moved _ _,
    c.trans (b.trans ready.last.symm)⟩

def Pass (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll false effective ts ∧ parse ts = some p ∧ Passed p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) : Pass (script false src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex false,read,verified checked⟩
end JsProof.Test262.TypedOwnInfinity
