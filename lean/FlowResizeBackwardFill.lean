import FlowLinearAsk
import FlowTypedRangeLookup
import FlowTypedStorageSetRead
import FlowTypedRangeHooks
import Test262TypedRABBackward

/-! Read the fill method of the live receiver, compute its interval by
the range machine, then thread concrete bytes through each numeric store.
Each cell retains the read-back law for every allowed encoding. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBackward
open TypedRABBackward (Row view)
open IteratorResize (owner span)
open TypedArrayResize (format)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Flow.Linear (Code machine effect require require_iff isolate ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABBackward.Program} {e : Element} {le : Bool} {b t full middle : Block} {r : Row}
  {xs ys : List Row} {h u : Bytes} {n v k : Nat}
open ForOf.Resize (conversion scalar load)
open TypedRangeComposition (member Linked normal)
open TypedRange (filler)

def Writes (e : Element) (le : Bool) (n v : Nat) (h : Bytes) : Nat → Bytes → Prop
  | 0,t => h = t
  | i+1,t => ∃ u, Writes e le n v h i u ∧
      TypedStorage.Cell (span e n) (format e) le i (conversion e v) (.primitive (scalar e v)) u t

theorem writes_iff : Writes e le n v h k u ↔ TypedRABBackward.Written e le n v h k u := by
  constructor
  · induction k generalizing u with
    | zero =>
      intro eq
      rw [Writes] at eq
      exact eq ▸ .start
    | succ i ih =>
      rintro ⟨prev,earlier,cell⟩
      exact .more (ih earlier) (TypedStorage.cell_iff.mp cell)
  · intro done
    induction done with
    | start => rfl
    | more _ write ih => exact ⟨_,ih,TypedStorage.cell_iff.mpr write⟩

def read (e : Element) (le : Bool) (i : Nat) : Code Block Objects.Value :=
  .read fun b => .done (load e le i b)

theorem read_iff :
    Trace (read e le k) b p.needle b ↔ load e le k b = p.needle := by
  rw [Trace,Flow.VM.execution_iff,Flow.Linear.runs_iff]
  exact ⟨fun eq => congrArg Prod.fst (Option.some.inj eq),fun eq => congrArg some (Prod.ext eq rfl)⟩

structure Filled (p : TypedRABBackward.Program) (e : Element) (le : Bool) (prior next : Block) : Prop where
  lookup : Trace (member "fill" filler e) () () () ∧
    Linked "fill" filler ⟨e,0,none⟩ (.live prior.size)
  layout : next = TypedRABBackward.block p.size e next.data
  length : (view.record e prior).length = some p.size
  converted : (format e).big = false ∧
    Trace (normal .numeric (some p.size) (.fill p.needle .undef .undef)) TypedRange.start
      (.normal (.fill (.number (.ofNat p.value)) 0 p.size)) TypedRange.start
  effects : Writes e le p.size p.value prior.data p.size next.data
  values : ∀ i, i < p.size → Trace (read e le i) next p.needle next

theorem filled_iff : Filled p e le b t ↔ TypedRABBackward.Filled p e le b t := by
  constructor
  · intro f
    exact ⟨(TypedRangeComposition.member_iff (name:="fill") (m:=filler) (l:=⟨e,0,none⟩) (cap:=.live b.size)).mp f.lookup,f.layout,f.length,
      ⟨f.converted.1,(TypedRangeComposition.normal_iff (k:=.numeric) (size:=some p.size) (q:=.fill p.needle .undef .undef)).mp f.converted.2⟩,
      writes_iff.mp f.effects,fun i lt => (read_iff (p:=p) (k:=i) (b:=t) (e:=e) (le:=le)).mp (f.values i lt)⟩
  · intro f
    exact ⟨(TypedRangeComposition.member_iff (name:="fill") (m:=filler) (l:=⟨e,0,none⟩) (cap:=.live b.size)).mpr f.lookup,f.layout,f.length,
      ⟨f.converted.1,(TypedRangeComposition.normal_iff (k:=.numeric) (size:=some p.size) (q:=.fill p.needle .undef .undef)).mpr f.converted.2⟩,
      writes_iff.mpr f.effects,fun i lt => (read_iff (p:=p) (k:=i) (b:=t) (e:=e) (le:=le)).mpr (f.values i lt)⟩

end JsProof.Test262.ResizeBackward
