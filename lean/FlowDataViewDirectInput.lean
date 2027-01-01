import FlowDataViewNewInstall
import FlowDataViewBytesArgument
import FlowDataViewBind
import Test262DataViewDirect

/-!
Evaluate the base into a new scope before resolving the offset and
length arguments. Resolution captures deferred conversion plans and
leaves the method table and byte history untouched.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewDirectComposition
open Objects Objects.DataViews Flow.Linear DataViewDirect
open DataViewRange (State)
open DataViewBytes (World Offset)
open DataViewFlow (Trace)
open DataViewBytesComposition (inside inside_eq)
open TypedArrayBrands (V)
variable {h t u : World} {r : Request} {args : Operands} {item : Statement} {event : Event}
  {xs ys p : DataViewDirect.Program} {log : List Event} {strict : Bool}


def base : Base → Code State V
  | .atom (.arg a) => DataViewFlow.init (.value a)
  | .atom .symbol => DataViewFlow.init .symbol
  | .array => DataViewFlow.heap.lift id (DataViewFlow.allocate .array)
  | .plain => DataViewFlow.heap.lift id (DataViewFlow.allocate .plain)
  | .buffer _ n => DataViewFlow.heap.lift id (DataViewFlow.allocate (.buffer (.live n)))

theorem base_eq (b : Base) (s : State) : effect (base b) s = b.eval s := by
  cases b with
  | atom a =>
    cases a with
    | arg x => exact DataViewFlow.init_eq s (.value x)
    | symbol => rfl
  | _ => rfl

def arguments (r : Request) : Code World Operands :=
  (inside (base r.base)).bind fun buf =>
    .read fun h =>
      fetch (offset h r.offset) fun start =>
      fetch (extent h r.length) fun count =>
        .done ⟨h.scope,buf,start,count⟩

theorem arguments_eq (r : Request) (h : World) :
    effect (arguments r) h = (r.resolve h).map fun x => (x,{h with scope := x.scope}) := by
  rw [arguments,Flow.Linear.sequence,inside_eq,base_eq,Request.resolve]
  cases r.base.eval h.scope with
  | none => rfl
  | some pair =>
    obtain ⟨buf,s⟩ := pair
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [effect]
    cases offset {h with scope := s} r.offset with
    | none => rfl
    | some start =>
      rw [fetch]
      dsimp only [Bind.bind,Option.bind]
      cases extent {h with scope := s} r.length <;> rfl

theorem arguments_iff :
    Trace (arguments r) h args t ↔ r.resolve h = some args ∧ t = {h with scope := args.scope} := by
  rw [Trace,trace_iff,arguments_eq]
  cases r.resolve h with
  | none => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | some x =>
    constructor
    · intro eq; cases eq;exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩;cases eq;rfl

end JsProof.Test262.DataViewDirectComposition
