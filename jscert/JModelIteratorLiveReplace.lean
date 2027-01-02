import JModelIteratorLiveSetup
import JModelIteratorAdapterConvert

/-!
The wrapper capture records a live target and a cached next method. Replacing either property retains this handle. A new table entry records the exact allocated method ID.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReplacement
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data Response)
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)
open IteratorClosure (on closedKey)
open IteratorLive (Body Definition Table Setup Command Wanted)
open IteratorFrom (ObjectResult initial)
open IteratorObserved (Field Fields)
variable {i j fn : ObjectId} {h t : Memory} {result : Objects.Completion V}
  {b : Body} {self v : V} {args : List V} {q : Request} {fixed : Bool} {fs : Table}
  {s z : IteratorLive.State} {st : Setup} {a : Definition} {cmd : Command}
  {commands : List Command} {p : IteratorLive.Program} {out : Response} {want : Wanted}
open IteratorAdapters (Convert convert_iff convert_checked)
open IteratorLive (Captured Replaced)
open IteratorFrom (property)
variable {opt : Option Body}

def Capture (fixed : Bool) (st : Setup) (s : IteratorLive.State) :=
  Convert fixed (IteratorLive.hooks st.receiver st.table) st.heap (.object st.receiver)
    (.normal s.handle) s.heap ∧
    s.handle.slot.isSome = true ∧ s.receiver = st.receiver ∧ s.table = st.table

theorem capture_iff : Capture false st s ↔ Captured st s :=
  and_congr convert_iff Iff.rfl

theorem capture_checked (this : V) :
    Capture true st s ↔ IteratorLive.capture st this = some s := by
  constructor
  · obtain ⟨⟨u,i,table⟩,hdl⟩ := s
    intro ok
    obtain ⟨ran,slot,who,fs⟩ := ok
    dsimp only at ran slot who fs
    rw [IteratorLive.capture,convert_checked.mp ran]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [slot,who,fs]
    rfl
  · intro ok
    obtain ⟨⟨status,t⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    cases status with
    | normal w =>
      obtain ⟨_,slot,last⟩ := Assign.bind_some_iff.mp rest
      cases last
      exact ⟨convert_checked.mpr ran,guarded slot,rfl,rfl⟩
    | _ => cases rest

def prepare (fs : Table) : Option Body → Code Memory (V × Table)
  | none => .done (.primitive .null,fs)
  | some body => (FromClient.allocate IteratorShape.ordinaryFunction).bind fun n =>
      .done (.object n,(n,body)::fs)

theorem prepare_iff :
    Ends (prepare s.table opt) s.heap (v,fs) h ↔ IteratorLive.allocate s opt = (v,h,fs) := by
  rw [relation,Flow.Linear.runs_iff]
  cases opt <;> constructor <;> intro eq <;> cases eq <;> rfl

def Replace (s : IteratorLive.State) (q : Request) (b : Option Body) (z : IteratorLive.State) :=
  ∃ v h, Ends (prepare s.table b) s.heap (v,z.table) h ∧
    Ends (IteratorObserved.put s.receiver (property q) v) h () z.heap ∧
    s.receiver = z.receiver ∧ s.handle = z.handle

theorem replaced : Replace s q opt z ↔ Replaced s q opt z :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr prepare_iff (and_congr IteratorObserved.put_iff Iff.rfl)

theorem replace_iff : Replace s q opt z ↔ IteratorLive.replace s q opt = some z := by
  refine ⟨?_,fun hit => replaced.mpr (IteratorLive.replaced hit)⟩
  obtain ⟨⟨t,j,table⟩,hdl⟩ := z
  rintro ⟨v,h,init,put,who,slot⟩
  dsimp only at put who slot
  rw [IteratorLive.replace,prepare_iff.mp init]
  dsimp only
  rw [IteratorObserved.written.mp put,who,slot]
  rfl

theorem fresh_method (set : Replace s q (some b) z) :
    z.table = (s.heap.nodes.length,b)::s.table ∧ s.handle = z.handle := by
  obtain ⟨v,t,init,_,_,slot⟩ := set
  have eq := prepare_iff.mp init
  exact ⟨(congrArg (fun x => x.2.2) eq).symm,slot⟩

end JsProof.JSCert.Registered.IteratorReplacement
