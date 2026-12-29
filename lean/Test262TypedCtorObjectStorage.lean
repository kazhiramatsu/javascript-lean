import Test262TypedCtorObjectObserve

/-!
Reconstruct typed-element writes and a valid physical byte history
for each endian choice. Read every asserted cell for all permitted
NaN encodings. Also prove the first out-of-range read cannot reach
the source Symbol property or any inherited value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Static (End Phase)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open TypedArrayFamily (Factory Family Features Visits)
open TypedArrays.Species (number)
open TypedStaticGate (iteratorKey ordinary)
open TypedStaticGate.Id (typed customProto src iter openIt next root arrayProto)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize)
open ByteConversions (Column atIndex)
open Assign (lengthKey indexKey)
open Iteration
open GeneratorControl (Flow)

open DataViews (Admits Update replay)
open TypedArrayIndex (Snapshot)
def nonnumber : Element → Datum
  | .float16 | .float32 | .float64 => .number .nan
  | _ => small 0

def decoded (p : Program) (e : Element) :=
  match p.source,p.expected with
  | .sparse ..,[a,_,x,y,_] => [a,nonnumber e,x,y,nonnumber e]
  | _,xs => xs

def test (p : Program) (e : Element) :=
  decide (TypedArrayWrite.isBig e = p.source.big ∧
    normalize e p.source.raw = some (decoded p e))

def audited (p : Program) := (p.source.family.elements true).all (test p)

theorem tested {p e half} (ok : audited p = true)
    (selected : e ∈ p.source.family.elements half) :
    TypedArrayWrite.isBig e = p.source.big ∧ normalize e p.source.raw = some (decoded p e) := by
  have valid := (p.source.family.admitted e half).mp selected
  have enabled := (p.source.family.admitted e true).mpr ⟨valid.1,.inl rfl⟩
  exact of_decide_eq_true ((Values.checked_all (test p) _).mp ok _ enabled)

def observed (h : Memory) (n : Nat) (xs : Column) (a : Snapshot) :=
  (∀ i d, atIndex xs i = some d → ∀ call fuel,
    TypedArrayIndex.fetch call a h (indexKey i) (.object a.record.id) fuel =
      some (.normal (.primitive d),h)) ∧
  (∀ call fuel, TypedArrayIndex.fetch call a h (indexKey n) (.object a.record.id) fuel =
      some (.normal .undef,h)) ∧
  (∀ call, TypedArrayIndex.fetch call a h SpeciesConstructor.ctorKey (.object a.record.id)
      h.nodes.length = some (.normal (.object typed),h))

def physical (p : Program) (z : End State) (a : Place) (e : Element) :=
  ∀ le, ∃ log, Committed (a.view e) le p.n z.heap.extra.raw (decoded p e) [] log ∧
    Admits Update.word log ∧ ∀ pick, Admits pick log →
    observed z.heap p.n (decoded p e) ⟨a.view e,le,replay pick log⟩

theorem stored {p z a e} (ok : Result p z a)
    (norm : normalize e p.source.raw = some (decoded p e)) : physical p z a e := by
  obtain ⟨_,_,_,_,raw,count,room,small,_⟩ := ok.order
  have len := (a.size e).trans (congrArg some count)
  intro le
  have fits : z.heap.extra.raw.length ≤ p.n := Nat.le_of_eq
    ((congrArg List.length raw).trans room)
  have decodedOK : normalize (a.view e).view.element z.heap.extra.raw = some (decoded p e) := by
    rw [raw];exact norm
  obtain ⟨log,wrote⟩ := commit (start:=[]) (Nat.le_of_lt small) len fits decodedOK le
    (by intro _ no;cases no)
  refine ⟨log,wrote,wrote.admits,?_⟩
  intro pick allowed
  let snap := Snapshot.mk (a.view e) le (replay pick log)
  have beyond := TypedJoinGrowth.absent (a:=snap) small (by
    change ¬ p.n < (a.view e).length.getD 0
    rw [len];exact Nat.lt_irrefl _)
  exact ⟨fun _ _ hit fn fuel => wrote.read allowed hit fn z.heap fuel,
    fun fn fuel => (TypedArrayIndex.missing (TypedSearch.key_proof small).canonical beyond
      z.heap fuel).2.2 fn _,ok.identity.constructor snap rfl⟩

def Receiver (a : Place) (n : Nat) (e : Element) :=
  TypedGetter.Returned ⟨e,0,some a.count⟩ (a.view e).capacity .length (number n)

theorem length {p z a} (ok : Result p z a) (e : Element) : Receiver a p.n e := by
  obtain ⟨_,_,_,_,_,count,_⟩ := ok.order
  have fits : (TypedArrays.View.mk e TypedArrayStates.bufferId 0 (some a.count)).Fits
      (a.count*e.bytes) := by
    refine ⟨Nat.zero_le _,?_⟩
    change 0 + _ ≤ _
    rw [Nat.zero_add]
    exact Nat.le_refl _
  unfold Receiver
  rw [← count]
  exact TypedGetter.read_live (l:=⟨e,0,some a.count⟩) fits
    (TypedArrays.live_length fits) .length
end JsProof.Test262.TypedCtorObject
