import Test262TypedOwnDetachWalk

/-!
The Script reads the real .buffer, detaches it, then uses for-in.
A value increment that would escape the bound cannot be reached.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnDetach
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

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  family : Family
  size : Nat
  expected : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def header : Reader Family := fun t => do
  let (name,t) ← word t
  let k ← match name with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some Family.big
    | _ => none
  return (k,← take [.lp,.word "function",.lp,.word "TA",.rp,.lc] t)

def detach (arg : String) : Parts := [.word "$DETACHBUFFER",.lp,.word arg,.dot,.word "buffer",
  .rp,.semi]

def introLoop : Parts := [.eq,.decimal 0,.semi,.word "for",.lp,.word "var",.word "key",
  .word "in",.word "sample",.rp,.lc]

def counter (name : String) : Reader Nat := fun t => do
  let (n,t) ← nat (← take (same ++ [.word name,.comma]) t)
  return (n,← finish t)

end Read

def parse (t : Tokens) : Option Program := do
  let (k,t) ← Read.header t
  let (n,t) ← nat (← take (binding "sample" ++ [.word "new",.word "TA",.lp]) t)
  let (name,t) ← word (← take ([.rp,.semi] ++ Read.detach "sample" ++ [.word "let"]) t)
  guard (name = "counter" ∨ name = "count")
  let t ← increment name (← take Read.introLoop t)
  let (expected,t) ← Read.counter name (← take [.rc] t)
  let [] ← TypedSpecies.Read.endPass t | none
  return ⟨k,n,expected⟩

def verify (p : Program) := decide (p.size ≤ 128 ∧ p.expected = 0)

structure Observed (p : Program) (e : Element) : Prop where
  made : Built (.direct p.size) e .passthrough
  buffer : TypedGetter.Returned ⟨e,0,some p.size⟩ (.live (p.size*e.bytes)) .buffer
    (.object TypedArrayStates.bufferId)
  detach : Detached ⟨e,0,some p.size⟩ (p.size*e.bytes)
  none : Bare ⟨e,0,some p.size⟩ (p.size*e.bytes)
  run : Objects.ForIn.Walk count projection (Objects.ForIn.start 0) [] projection
  counter : projection.extra = p.expected

def Passed (p : Program) :=
  (∀ flags : Features, flags.direct = [.passthrough]) ∧
  ∀ half, Visits (Observed p) (p.family.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨small,answer⟩ := of_decide_eq_true ok
  refine ⟨Features.only_passthrough,fun _ => TypedArrayFamily.visits_iff.mpr fun e _ => ?_⟩
  obtain ⟨created,read⟩ := TypedGetter.direct small e .buffer
  exact ⟨created,read,TypedArraySetup.detach _ _,bare _ _,projected.1,answer.symm⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedOwnDetach
