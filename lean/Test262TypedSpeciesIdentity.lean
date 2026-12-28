import Test262TypedSpeciesIdentityStore

/-!
A successful result compares by identity with the constructor return
and every asserted element is recovered from the final byte image.
For an omitted subarray end the three formal bindings also agree
under a hypothetical padded undefined. No body here reads arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesIdentity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpeciesRegionArgs (capture stored installed)
open TypedSpeciesDefault (fresh fresh_length emit produced transferable Writes returned)
open DataViews (Bytes zeros)
open TypedSpeciesCount (Operation Body Applied image computed collected Collected Created
  callArgs map_length blank Copied copyWindow copied)
open TypedArrayIndex (Filled exactCell)
open TypedSpeciesRegionArgs (sliced sliced_length)

def Task.lookup : Task → TypedSpecies.Op
  | .callback _ isMap fn => (select isMap fn).lookup
  | .window _ share => if share then .subarray else .slice

def emptyArgs (share : Bool) : TypedArrays.Species.Arguments :=
  if share then .region sourceBuffer 0 (some 0) else .size 0

theorem empty_minimum (share : Bool) : (emptyArgs share).minimum = 0 := by
  cases share <;> rfl

def Task.check (a : Input) (ys : Column) : Task → Bool
  | .callback d isMap fn =>
    match image a (select isMap fn) with
    | none => false
    | some xs => d.accepts a.family true xs ys
  | .window (.existing init) _ => (Destination.existing init).accepts a.family false [] ys
  | .window (.counted n) _ =>
    (Destination.counted n).checked &&
      decide (a.cells.length = ys.length+1 ∧ a.cells.drop 1 = ys)

def verify (p : Program) := p.source.valid && p.task.check p.source p.expected

open TypedSpeciesRegionArgs (Requested requested Forwarded forwarded)

structure Sharing (a : Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (calls : Nat) (ys : Column) : Prop where
  request : Requested a k f ys.length
  forwarded : ∀ extra,
    let args := TypedSpeciesRegionArgs.selected k (tracks f) ys.length
    Forwarded k (tracks f) ys.length (TypedSpeciesRegionArgs.observed extra args) ∧
      Returned a k f (.counted calls) args (sliced k (tracks f) ys.length) extra
  contents : Observed (sliced k (tracks f) ys.length) le (aliased mem) ys

inductive Executed (a : Input) (k : Element) (f : Factory) (le : Bool) (mem : Bytes) :
    Task → Column → Prop where
  | map :
      Returned a k f d (.size a.cells.length) (fresh (d.kind a.family k true)
        (d.length a.cells.length)) false →
      Collected a .map fn k f le mem xs →
      Written a k f le mem d true (.size a.cells.length) xs ys →
      Executed a k f le mem (.callback d true fn) ys
  | filter : Collected a .filter fn k f le mem xs →
      Written a k f le mem d true (.size xs.length) xs ys →
      Executed a k f le mem (.callback d false fn) ys
  | empty : Written a k f le mem (.existing init) false (emptyArgs share) [] ys →
      Executed a k f le mem (.window (.existing init) share) ys
  | slice : a.cells.drop 1 = ys →
      Returned a k f (.counted n) (.size ys.length) (fresh k ys.length) false →
      Copied mem k 1 ys.length last → Observed (fresh k ys.length) le last ys →
      Executed a k f le mem (.window (.counted n) false) ys
  | subarray : Sharing a k f le mem n ys →
      Executed a k f le mem (.window (.counted n) true) ys

variable {a : Input} {k : Element} {f : Factory} {le : Bool} {mem : Bytes}
    {task : Task} {ys : Column}

theorem checked (valid : a.valid = true) (inside : k ∈ a.family.elements true)
    (ready : Prepared a.sample k f le mem) (ok : task.check a ys = true) :
    Executed a k f le mem task ys := by
  cases task with
  | callback d isMap fn =>
    rw [Task.check] at ok
    cases run : image a (select isMap fn) with
    | none => rw [run] at ok;cases ok
    | some xs =>
      rw [run] at ok
      cases isMap
      · exact .filter (collected valid ready run) (written f le mem inside rfl ok)
      · have pass : Collected a .map fn k f le mem xs := collected valid ready run
        have size := map_length pass
        have done := written (args:=.size a.cells.length) f le mem inside size.symm ok
        have made := done.1
        rw [size] at made
        exact .map made pass done
  | window dst share =>
    cases dst with
    | existing init =>
      exact .empty (written f le mem inside (empty_minimum share) ok)
    | counted n =>
      obtain ⟨count,result⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨size,rfl⟩ := of_decide_eq_true result
      cases share
      · have move := copied mem k 1 (a.cells.drop 1).length
        refine .slice rfl (producedResult _ _ _ _ _ _ _ count rfl ?_) move (observed_copy ready move)
        exact ⟨⟨_,fresh_length ..,Nat.le_refl _⟩,rfl⟩
      · refine .subarray ⟨requested ready size,?_,observed_view ready size⟩
        intro extra
        refine ⟨forwarded ..,producedResult _ _ _ _ _ _ _ count rfl ?_⟩
        exact ⟨⟨_,sliced_length ..,Nat.zero_le _⟩,rfl⟩

def Passed (p : Program) :=
  TypedSpeciesRegionArgs.Installed ∧ Complete p.source (fun k f le mem =>
    TypedSpecies.Inherited (p.source.sample.request.layout k f) p.task.lookup ∧
    Executed p.source k f le mem p.task p.expected) false

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨valid,done⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨installed,TypedSpeciesDefault.uniform valid fun _ _ _ _ member ready =>
    ⟨TypedSpecies.lookup _ _,checked valid member ready done⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedSpeciesIdentity
