import Test262IteratorLocateSearch
import Test262IteratorLocateJoin

/-!
Link each access to the current shared Data Block and derive the
result for every enabled typed-array constructor and byte order.
A rejected command cannot count as a negative array search.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial emitted)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat name)
open Assign (lengthKey indexKey)

def run (vs : Views) (s : Buffer) (big : Bool) (q : Query) :=
  let r := vs.get q.view
  match q.call with
  | .search m v n d => search r s big m v n d
  | .join expected => join r s big expected

def test (vs : Views) (s : Buffer) (q : Query) := run vs s false q && run vs s true q

def Correct (r : Region) (s : Buffer) (big : Bool) : Call Nat → Prop
  | .search m v n d => ∃ z, Searched r s big m v n d z
  | .join expected => Joined r s big expected

structure Inspected (vs : Views) (e : Element) (le : Bool)
    (s : Buffer) (b : Block) (q : Query) : Prop where
  stored : Image e le s b
  access : Access (vs.get q.view) s e le b
  helperValue : ∀ derived n, helper e derived n = some (emitted (format e).big n)
  result : Correct (vs.get q.view) s (format e).big q.call

variable {vs : Views} {q : Query} {s : Buffer} {b : Block} {e : Element} {le : Bool}

theorem inspected (image : Image e le s b) (ok : test vs s q = true) :
    Inspected vs e le s b q := by
  obtain ⟨numeric,big⟩ := Bool.and_eq_true_iff.mp ok
  have selected : run vs s (format e).big q = true := by
    cases (format e).big
    · exact numeric
    · exact big
  refine ⟨image,access _ image,helper_kind e,?_⟩
  rw [run] at selected
  cases eq : q.call with
  | search =>
    rw [eq] at selected
    exact searched image.bound selected
  | join =>
    rw [eq] at selected
    exact joined image.bound selected

def engine (vs : Views) : Engine Query :=
  ⟨test vs,Inspected vs,fun image ok => inspected image ok⟩

def Script.actionsOnly (p : Script) : IteratorStable.Module Unit Query :=
  ⟨p.setup,[],p.actions⟩

def Script.both (p : Script) := p.actionsOnly.passes (engine p.setup.views)

structure Passed (items : List Piece) (p : Script) : Prop where
  bindings : ∃ rest, items = .setup p.setup :: rest ∧ Linked [] rest p.actions
  executed : IteratorStable.Executed p.actionsOnly (engine p.setup.views)

variable {items : List Piece} {p : Script} {src header body : String} {ts : Tokens}

theorem sound (bound : grouped items = some p) (ok : p.both = true) : Passed items p :=
  ⟨grouped_sound bound,IteratorStable.executes ok⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts items p, LexedWith lexAll strict effective ts ∧ Read.parts 512 ts = some items ∧
    grouped items = some p ∧ Passed items p

theorem passBoth (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (source : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨items,parts,eq⟩ := unpack source
  exact ⟨ts,items,p,lexedWith lexAll bind comment lex mode,parts,eq,sound eq checked⟩
end JsProof.Test262.IteratorLocate
