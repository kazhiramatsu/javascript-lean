import FlowTypedSetTablesEntry
import FlowTypedSetStorePort
import FlowTypedSetStorePrefix
import Test262TypedSetOffset

/-! Convert the user-supplied argument through the ordinary object
hooks. Retain the call history and independently check the copy with
that same argument as part of the transfer machine. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffsetComposition
open TypedSetOffset
open TypedArrayFamily (Family Factory Features Visits)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (remote End)
open Objects.DataViews (Bytes)
open TypedSetCopy (slots load)
open TypedSetStore (Representative State)
open TypedSetStoreComposition (Built built_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (Code effect sequence isolate)
open Flow.TypedTransfer (Execution execution_iff Models)
open GeneratorMeta (V)
open ByteConversions (Column)
open DataViewFlow (Trace)
variable {a b : Witness} {h t : Bytes} {le half : Bool} {x : Arg} {i : Nat}
  {f : Factory} {e : Element} {k : Family} {xs ys : Column} {s : Supply} {r : Row}
  {p : TypedSetOffset.Program}
open Values (Number)

def conversion (x : Arg) (v : V) :
    Code (TypedSetStore.Memory TypedSetOffset.Trace) (Objects.Completion Number) :=
  TypedTransferPlans.number (dispatch x.hooks.call) x.hooks.callable v

theorem convert_effect (x : Arg) (v : V) (g : TypedSetStore.Memory TypedSetOffset.Trace) :
    effect (conversion x v) g = x.hooks.numberOf g v :=
  TypedTransferPlans.number_effect (dispatches x.hooks.call) x.hooks.callable v g

def number (x : Arg) (v : V) : Code (Objects.Heap Bytes) (Objects.Completion Number) :=
  (isolate (x.heap {}) (conversion x v)).bind fun result =>
    match result.1 with
    | .normal d => .done (.normal d)
    | _ => .blocked "unsupported offset"

theorem number_effect (x : Arg) (a b : Witness) (v : V) (g : Objects.Heap Bytes) :
    effect (number x v) g = (x.ops a b).toNumber g v := by
  rw [number,sequence,Flow.Linear.isolate_eq,convert_effect,Arg.ops]
  dsimp only
  cases x.hooks.numberOf (x.heap {}) v with
  | none => rfl
  | some value => cases value with | mk status h => cases status <;> rfl

def port (x : Arg) (a b : Witness) : Flow.TypedTransfer.Port Bytes :=
  {Flow.TypedTransfer.rawPort (slots a b) (load a b) with number := number x}

theorem models (x : Arg) (a b : Witness) : Models (port x a b) (x.ops a b) :=
  let base := Flow.TypedTransfer.raw_models (slots a b) (load a b)
  ⟨base.fire,number_effect x a b,base.box,base.put,base.copy⟩

def TypedMove (x : Arg) (a b : Witness) (i : Nat) (h t : Bytes) :=
  (∃ d, Trace (conversion x x.value) (x.heap {}) (.normal d) (x.heap {} x.calls) ∧
    Objects.ArraySearch.truncate d = .natural i) ∧
  Execution (port x a b) (remote a b x.value) (x.ops a b)
    ⟨[],h⟩ .start ⟨.result,.normal,⟨[],t⟩⟩

theorem move_iff : TypedMove x a b i h t ↔ Actual x a b i h t := by
  rw [TypedMove,Actual,execution_iff (models x a b)]
  apply and_congr _ Iff.rfl
  apply exists_congr
  intro d
  rw [DataViewFlow.Trace,Flow.Linear.trace_iff,convert_effect]

def Assigned (r : Row) (xs : Column) (e : Element) (f : Factory) (le : Bool) (src : Bytes) :=
  ∃ i dst last,
    let entry := r.entry i
    let s := stored xs
    Trace (expect (r.offset.index = some i)) () () () ∧
    TypedSetTablesComposition.Row s entry e f le src dst last ∧
    TypedMove r.offset (entry.source s e f) (entry.target e f) i (s.pair src dst) last

theorem assigned_iff : Assigned r xs e f le h ↔ Written r xs e f le h := by
  constructor
  · rintro ⟨i,dst,last,index,row,move⟩
    exact ⟨i,dst,last,expect_iff.mp index,TypedSetTablesComposition.row_iff.mp row,
      move_iff.mp move⟩
  · rintro ⟨i,dst,last,index,row,move⟩
    exact ⟨i,dst,last,expect_iff.mpr index,TypedSetTablesComposition.row_iff.mpr row,
      move_iff.mpr move⟩

end JsProof.Test262.TypedSetOffsetComposition
