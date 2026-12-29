import Test262TypedRABLocateLink
import Test262TypedRABLocateJoin
import Test262TypedRangeRealm

/-!
For every live view and every endian order, link each query to its
method lookup, validation and typed execution. A TypeError assertion must
correspond to an invalid receiver. Out-of-bounds views do not supply a
normal empty result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory initial emitted atIndex concrete projected)
open IteratorStable (Setup Action Engine)
open IteratorLocate (Raw Call Line)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name)
open IteratorLocate (helper helper_kind access Access)
open TypedArrayBrands (Entry resolve)
open TypedRABCallback (validated)

def method : Call Nat → Entry
  | .search .includes .. => ⟨14,.prototype,"includes",1,.validate⟩
  | .search .indexOf .. => ⟨15,.prototype,"indexOf",1,.validate⟩
  | .join _ => ⟨16,.prototype,"join",1,.validate⟩
  | .search .lastIndexOf .. => ⟨18,.prototype,"lastIndexOf",1,.validate⟩

theorem lookup (c : Call Nat) (l : TypedArrayStates.Layout) (cap : TypedArrays.Capacity) :
    TypedRange.Lookup (method c).key (method c) l cap := by
  have found : resolve .prototype (method c).key = some (method c) := by
    cases c with
    | join => rfl
    | search m => cases m <;> rfl
  have route : (method c).route = .validate := by
    cases c with
    | join => rfl
    | search m => cases m <;> rfl
  refine ⟨(TypedArrayStates.inherited_method found l cap []).1,?_⟩
  intro args
  exact (TypedArrayStates.inherited_method found l cap args).2.trans (by rw [route])

def operation (r : Region) (s : Buffer) (big raises : Bool) : Call Nat → Bool
  | .search m v n d => search r s big m v n d raises
  | .join expected => join r s big expected raises

def run (vs : Views) (s : Buffer) (big : Bool) (q : Query) :=
  let r := vs.get q.raw.view
  decide (q.raises = (r.length s.size).isNone) && operation r s big q.raises q.raw.call

def test (vs : Views) (s : Buffer) (q : Query) := run vs s false q && run vs s true q

def Correct (r : Region) (s : Buffer) (e : Element) (b : Block) (raises : Bool) : Call Nat → Prop
  | .search m v n d => Searched r s (format e).big m v n d raises
  | .join expected => Joined r s e b expected raises

structure Inspected (vs : Views) (e : Element) (le : Bool)
    (s : Buffer) (b : Block) (q : Query) : Prop where
  stored : Image e le s b
  access : Access (vs.get q.raw.view) s e le b
  helperValue : ∀ derived n, helper e derived n = some (emitted (format e).big n)
  dispatch : let r := vs.get q.raw.view
             let m := method q.raw.call
             TypedRange.Lookup m.key m ⟨e,r.offset * e.bytes,r.count⟩ (.live b.size)
  length : let r := vs.get q.raw.view
           (r.record e b).length = r.length s.size
  validation : let w := (vs.get q.raw.view).record e b
               validated w = expect q.raises w
  result : Correct (vs.get q.raw.view) s e b q.raises q.raw.call

variable {vs : Views} {q : Query} {s : Buffer} {b : Block} {e : Element} {le : Bool}

theorem inspected (image : Image e le s b) (ok : test vs s q = true) :
    Inspected vs e le s b q := by
  obtain ⟨numeric,big⟩ := Bool.and_eq_true_iff.mp ok
  have selected : run vs s (format e).big q = true := by
    cases (format e).big
    · exact numeric
    · exact big
  obtain ⟨raises,done⟩ := Bool.and_eq_true_iff.mp selected
  let r := vs.get q.raw.view
  have mode : q.raises = (r.length s.size).isNone := of_decide_eq_true raises
  refine ⟨image,access _ image,helper_kind e,lookup _ _ _,IteratorResize.measured image,?_,?_⟩
  · rw [mode]
    cases check : r.length s.size with
    | none => exact (TypedRABStable.invalid image check).2
    | some n =>
      exact TypedSpeciesDefault.valid_result (Eq.trans (IteratorResize.measured image) check)
  · cases eq : q.raw.call with
    | search =>
      rw [eq] at done
      exact searched image (access _ image) done
    | join =>
      rw [eq] at done
      exact joined image done

def engine (vs : Views) : Engine Query :=
  ⟨test vs,Inspected vs,fun image ok => inspected image ok⟩

def Script.actionsOnly (p : Script) : IteratorStable.Module Unit Query :=
  ⟨p.setup,[],p.actions⟩

def Script.both (p : Script) := p.actionsOnly.passes (engine p.setup.views)

structure Passed (items : List Piece) (p : Script) : Prop where
  bindings : Bound items p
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
end JsProof.Test262.TypedRABLocate
