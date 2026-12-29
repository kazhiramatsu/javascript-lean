import Test262TypedRABFloatBranch

/-!
For every allowed NaN encoding, ordered typed searches inspect the
same decoded values. Each supplied argument is a Number; includes
uses SameValueZero and the two index methods use strict equality.
The write semantics covers ignored out-of-bounds assignments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABFloat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open DataViews (Bytes zeros)
open IteratorResize (owner extent)
open IteratorFloat (Assertion state initial item physical Image Effects Standard)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open TypedArrays.Search (Input Backing Invoked Matched)
open TypedRABCallback (validated)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorFloat.lexAll

def check : Reader Assertion := fun t => do
  let ((m,out),t) ← TypedRABProbe.Read.head .tracking t
  let (x,t) ← number t
  let (expected,t) ← IteratorSearch.Read.finish out (← take [.rp] t)
  return (⟨m,x,expected⟩,t)

def parse (t : Tokens) : Option Program := do
  let (n,t) ← IteratorSearch.Read.bytesFor "floatCtors" t
  let ((.tracking,false),t) ← IteratorSearch.Read.array n t | none
  let (ws,t) ← IteratorFloat.Read.several IteratorFloat.Read.write 13 t
  let (first,t) ← check t
  let (rest,t) ← IteratorFloat.Read.several check 8 t
  let [] ← take [.rc] t | none
  return ⟨n,ws,first::rest⟩

def verify (p : Program) := decide (0 < p.size) && IteratorFloat.verify p

structure Complete (p : Program) (le : Bool) (e : Element) : Prop where
  ordinary : ∃ h, Effects p.size e le zeros p.writes h ∧ Standard p.size e le zeros p.writes h
  validated : ∀ h, validated (state p.size e le h).record = .normal (state p.size e le h).record
  choices : ∀ h, Effects p.size e le zeros p.writes h →
    Image p.size e le p.contents h ∧ Performed p e le h p.checks
  same : ∀ h t, Effects p.size e le zeros p.writes h → Effects p.size e le zeros p.writes t →
    ∀ j, j < p.size → (state p.size e le h).value j = (state p.size e le t).value j

def Passed (p : Program) :=
  ∀ le enabled, TypedArrayFamily.Visits (Complete p le) (IteratorFloat.constructors enabled)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have live : 0 < p.size := of_decide_eq_true a
  intro le enabled
  apply TypedArrayFamily.visits_iff.mpr
  intro e hit
  have member := IteratorFloat.member hit
  have done := IteratorFloat.completes b member le
  refine ⟨done.ordinary,fun _ => TypedSpeciesDefault.valid_result (IteratorFloat.length ..),?_,?_⟩
  · intro h effects
    obtain ⟨image,ts⟩ := done.choices h effects
    exact ⟨image,performed live ts⟩
  · intro h t first last _ inside
    exact IteratorFloat.independent member first last inside

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRABFloat
