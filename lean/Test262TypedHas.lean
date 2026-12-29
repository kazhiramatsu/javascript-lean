import Test262TypedHasRead

/-!
Synchronous assertions and the single caught trap across all helper
factories. The bytes are arbitrary and the sample is fresh per visit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built factories tracks)
open TypedArrayIndex (Snapshot Classified)
open Proxies
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish nat)
open TypedWindow (Roster roster)
open Assignments (ascii)

def report (proxy : Bool) :=
  if proxy then [true,false,true] else [true,true,true,false,false]

def verify (p : Program) := decide (p.expected = report p.proxy)

def Oracle (a : Snapshot) (p : Program) :=
  if p.proxy then Trapped a ∧ p.expected = [true,false,true]
  else Inherits a ∧ p.expected = [true,true,true,false,false]

structure Observed (p : Program) (e : Element) (f : Factory) : Prop where
  make : Built (.via 1) e f
  execution : ∀ le data, Oracle (projected e f le data) p

def Passed (p : Program) := Roster p.family (Observed p)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  have results := of_decide_eq_true ok
  refine roster (fun flags half e member f mem =>
    ⟨TypedArraySetup.built (q:=.via 1) (flags:=flags) rfl mem,fun le data => ?_⟩)
  have valid : Valid (projected e f le data) := ⟨rfl,live _ _ _ _⟩
  unfold Oracle
  rw [results]
  cases p.proxy
  · exact ⟨inherits valid,rfl⟩
  · exact ⟨trapped valid,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedHas
