import FlowTypedSetCastResizeChange
import FlowTypedCallbackWriteIndexed

/-! The indexed setter receives the new heap after conversion. In
particular an element lost to a resize is unavailable for commit. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCastResizeComposition
open TypedSetCastResize
open Flow.Linear (Code effect sequence fetch require isolate isolate_eq lookup_eq continue_eq)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
open Values (Datum Number)
open Compound.BinaryArithmetic (sum)
open Objects (Completion Resizable.resize)
open Objects.TypedArrays.Transfer (End)
variable {p : TypedSetCastResize.Program} {h t : Local} {s u : State} {op : TypedSetCastResize.Op} {v : V}
  {z : End State}
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open TypedTransferPlans (raw raw_effect)
open Objects.Assign (indexKey)
abbrev Backing := TypedArrayWrite.State State

def fire (p : TypedSetCastResize.Program) : Dispatcher State Empty Empty := fun fn self args =>
  match fn,self,args with
  | 3,.object 1,[] => invoke .grow
  | 4,.object 2,[] => invoke .shrink
  | 5,.object 0,[] => .read fun h =>
    .write {h with extra:={h.extra with getter:=h.extra.getter+1}} (.done (.normal (num p.count)))
  | _,_,_ => .done .typeError

theorem dispatches (p : TypedSetCastResize.Program) : Dispatches Flow.Linear.machine (fire p) p.calls := by
  intro fn self args h r t
  rw [Flow.Linear.runs_iff]
  have eq : effect (fire p fn self args) h = some (p.calls fn self args h) := by
    rcases fn with _|(_|(_|(_|(_|(_|_)))))
    · rfl
    · rfl
    · rfl
    · rcases self with _|(_|(_|_))|_ <;> try rfl
      cases args with
      | nil => exact invoke_effect .grow h
      | cons => rfl
    · rcases self with _|(_|(_|(_|_)))|_ <;> try rfl
      cases args with
      | nil => exact invoke_effect .shrink h
      | cons => rfl
    · rcases self with _|(_|_)|_ <;> cases args <;> rfl
    · rfl
  rw [eq]

def callable (v : V) := decide (v = .object 3 ∨ v = .object 4)

def primitive (p : TypedSetCastResize.Program) :
    V → Code Backing (Objects.Completion Datum)
  | .object id => .read fun s =>
    (isolate s.heap (raw (fire p) callable (.object id))).bind fun test =>
      .write (active test.2) (.done test.1)
  | .primitive d => .done (.normal d)
  | .symbol _ => .done .typeError

theorem primitive_effect (p : TypedSetCastResize.Program) (x : V) (s : Backing) :
    effect (primitive p x) s = TypedArrayWrite.raw p.primitive s x := by
  cases x with
  | object i =>
    rw [primitive,effect,sequence,isolate_eq,raw_effect (dispatches p),TypedArrayWrite.raw,
      Program.primitive]
    rw [show TypedTransferPlans.coercion p.calls callable = p.coercion from rfl,
      TypedTransferPlans.symbol]
    cases TypedPrimitive.raw p.coercion Symbols.Constant.toPrimitive.id s.heap (.object i) with
    | none => rfl
    | some pair => cases pair; rfl
  | _ => rfl

end JsProof.Test262.TypedSetCastResizeComposition
