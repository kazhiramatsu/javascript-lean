import FlowBufferSlotsBatch
import FlowSeries

/-!
The borrowed accessor is read from the descriptor object produced by
reflection. Every invocation has the original receiver and no arguments.
An unsupported computation or another abrupt completion is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSlotsComposition
open Values Objects Objects.Buffers Flow.Linear BufferSlots
open DataViewFlow (Trace)
variable {g : Group} {gs rest : List Group} {k : Accessor} {s t : Slots}
  {q : Family} {ty strict withHelper : Bool} {p : BufferSlots.Program} {r : Record}
abbrev World := Heap (Option Slots)
abbrev Reply := Objects.Completion Objects.Value
variable {world next : World} {raw : Objects.Value} {xs ys : List Objects.Value}


def demandObject (x : Code World Reply) : Code World ObjectId :=
  x.bind fun
    | .normal (.object id) => .done id
    | _ => .blocked "missing descriptor or getter"

def extractGetter (k : Accessor) : Code World ObjectId :=
  (demandObject (.action (fun h => Reflection.ordinary 0 (dispatch k) h 2 (.own k.key))
    "descriptor lookup")).bind fun id =>
      demandObject (.action (fun h => Objects.get (dispatch k) h id
        Properties.Field.getter.key (.object id) 2) "getter read")

theorem getter_eq (k : Accessor) (b : Option Slots) :
    effect (extractGetter k) (realm k b false) = some (1,described k b) := by
  obtain ⟨own,get,_⟩ := extracted k b
  rw [extractGetter,Flow.Linear.sequence,demandObject,Flow.Linear.sequence,
    Flow.Linear.action,Reflection.performed_iff.mpr own]
  dsimp only [Bind.bind,Option.bind,effect]
  rw [demandObject,Flow.Linear.sequence,Flow.Linear.action,get_iff.mp get]
  rfl

def protect (body : Code World Reply) : Code World Unit :=
  body.bind fun
    | .typeError => .done ()
    | _ => .blocked "expected TypeError"

def property (k : Accessor) (id : Nat) : Code World Reply :=
  .action (fun h => Buffers.lookup k h id) "property read"

theorem prototype_ok (k : Accessor) :
    effect (protect (property k 2)) (realm k none false) =
      some ((),realm k none false) := by
  rw [protect,Flow.Linear.sequence,property,Flow.Linear.action,Buffers.prototype]
  rfl

def rejection (k : Accessor) (getter : ObjectId) (x : Objects.Value) : Code World Unit :=
  protect (.action (fun h => some (dispatch k getter x [] h)) "getter call")

theorem reject_iff :
    Trace (rejection k 1 raw) world () next ↔
      dispatch k 1 raw [] world = (.typeError,world) ∧
        matchesBrand k (receiver world raw) = false ∧ next = world := by
  rw [Trace,trace_iff,rejection,protect,Flow.Linear.sequence,Flow.Linear.action,
    dispatch,← rejected]
  cases inspect k (receiver world raw) <;> simp [effect,Bind.bind,Option.bind,eq_comm]

def denials (k : Accessor) (getter : ObjectId) := Flow.Series.compile (rejection k getter)

theorem denials_iff :
    Trace (denials k 1 xs) world () next ↔
    (∀ x ∈ xs, dispatch k 1 x [] world = (.typeError,world) ∧
      matchesBrand k (receiver world x) = false) ∧ next = world := by
  induction xs generalizing world with
  | nil =>
    rw [Trace,Flow.VM.execution_iff,denials,Flow.Series.empty]
    exact ⟨fun eq => ⟨(fun x m => nomatch m),eq.symm⟩,fun h => h.2.symm⟩
  | cons x xs ih =>
    rw [Trace,Flow.VM.execution_iff,denials,Flow.Series.cons]
    constructor
    · rintro ⟨mid,first,tail⟩
      obtain ⟨threw,bad,rfl⟩ := reject_iff.mp (Flow.VM.execution_iff.mpr first)
      obtain ⟨rest,same⟩ := ih.mp (Flow.VM.execution_iff.mpr tail)
      refine ⟨?_,same⟩
      intro y mem
      cases mem with
      | head => exact ⟨threw,bad⟩
      | tail _ m => exact rest _ m
    · rintro ⟨all,rfl⟩
      have head := all x (.head _)
      exact ⟨_,Flow.VM.execution_iff.mp (reject_iff.mpr ⟨head.1,head.2,rfl⟩),
        Flow.VM.execution_iff.mp (ih.mpr ⟨fun y m => all _ (.tail _ m),rfl⟩)⟩

theorem denials_append {getter : ObjectId} :
    Trace (denials k getter (xs ++ ys)) world () next ↔
      ∃ mid, Trace (denials k getter xs) world () mid ∧ Trace (denials k getter ys) mid () next :=
  Flow.Series.trace_append

end JsProof.Test262.BufferSlotsComposition
