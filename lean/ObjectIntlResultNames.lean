import ObjectIntlResultSlots
import ObjectIntlResultVisits
import ObjectIntlLegacy

/-!
The order checker consumes the supplied sequence independently of the
slots and asserts every indexOf comparison. Resolve the native receiver
gate with and without the optional legacy path. The payload parameter
abstracts all unobserved slot values, including an array of categories.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResultTable
open Values (Text checked_all)
open Enumerate (spelling)
variable {S : Type} {f : Form} {ks ws : Names}

theorem Selection.le (s : Selection ks ws) : ws.length ≤ ks.length := by
  induction s with
  | done => exact Nat.zero_le _
  | skip _ ih => exact Nat.le_succ_of_le ih
  | take _ ih => exact Nat.succ_le_succ ih

def checked (f : Form) (expected : Names) :=
  allowed f.layout && matchRows f.layout expected && expected.all f.assigned

structure Ordered (f : Form) (host : Host) (expected : Names) : Prop where
  good : Good (f.keys host)
  order : Selection (f.keys host) expected

theorem Selection.member {k : Text} (s : Selection ks ws) (hit : k ∈ ws) : k ∈ ks := by
  induction s with
  | done => cases hit
  | skip _ ih => exact .tail _ (ih hit)
  | take _ ih =>
    cases hit with
    | head => exact .head _
    | tail _ later => exact .tail _ (ih later)

/-- A requested omitted key is absent for every choice of slot values.
    This rules out a key-order proof for unsupported extension keys or
    a best-fit pattern missing a component. -/
theorem Ordered.necessary {host : Host} (o : Ordered f host ws) :
    Compatible f host ws := by
  intro k member
  have hit := (List.mem_filter.mp (o.order.member member)).2
  rw [Form.present,Bool.and_eq_true] at hit
  exact hit.2

theorem absent {host : Host} {k : Text} (none : f.provided host k = false)
    (shape : Good f.layout) (fill : Payload) :
    (result fill (f.keys host)).own (.string k) = Option.none := by
  let r := result fill (f.keys host)
  have denied : Key.string k ∉ r.ownKeys := by
    change Key.string k ∉ (result fill (f.keys host)).ownKeys
    rw [(show Good (f.keys host) from shape.filter _).keys]
    have away : k ∉ f.keys host := by
      intro hit
      have conflict := (List.mem_filter.mp hit).2
      rw [Form.present,none,Bool.and_false] at conflict
      cases conflict
    generalize f.keys host = names at away ⊢
    clear shape none
    induction names with
    | nil => intro bad; cases bad
    | cons x xs ih =>
      intro bad
      cases bad with
      | head => exact away (.head _)
      | tail _ mem => exact ih (fun hit => away (.tail _ hit)) mem
  change r.own _ = _
  cases eq : r.own (.string k) with
  | none => rfl
  | some d =>
    have seen := (r.mem_ownKeys (.string k)).mpr (by rw [eq]; rfl)
    exact False.elim (denied seen)

theorem orderedNames (ok : checked f ws = true) {host : Host} (valid : Compatible f host ws) :
    Ordered f host ws := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true,checked_all] at ok
  refine ⟨(admitted ok.1.1).filter _,(selects ok.1.2).survives _ ?_⟩
  intro key mem
  rw [Form.present,ok.2 key mem,valid key mem]; rfl

def method (s : Service) (o : Legacy.Ops S) (enabled : Bool)
    (slots : Slots) (self : Value) (h : Heap S)
    (k : ObjectId → List Value → Heap S → Option (Outcome S ObjectId)) :=
  match s with
  | .dateTime => Legacy.method o enabled .date slots self [] h k
  | .number => Legacy.method o enabled .number slots self [] h k
  | _ => enter slots s.name self [] h k

theorem accepted {s : Service} {slots : Slots} {i : ObjectId}
    (valid : slots i s.name = true) (o : Legacy.Ops S) (enabled : Bool) (h : Heap S)
    (k : ObjectId → List Value → Heap S → Option (Outcome S ObjectId)) :
    method s o enabled slots (.object i) h k = k i [] h := by
  cases s <;> try exact Intl.accepts valid k
  · rw [method,Legacy.method,Legacy.branded (f:=.date) valid]
    exact Intl.accepts valid k
  · rw [method,Legacy.method,Legacy.branded (f:=.number) valid]
    exact Intl.accepts valid k

def materialize (f : Form) (host : Host) (fill : Payload)
    (_self : ObjectId) (_args : List Value) (h : Heap S) : Option (Outcome S ObjectId) :=
  let (i,t) := h.allocate (result fill (f.keys host))
  some (.normal i,t)

def locale := Options.ascii "locale"

structure Execution (f : Form) (host : Host) (fill : Payload)
    (o : Legacy.Ops S) (enabled : Bool) (slots : Slots) (self : ObjectId) (h : Heap S)
    (factory : Arrays.Factory S) (call : Calls S) (box : Assign.Boxing S)
    (expected : Names) (i : ObjectId) (t : Heap S) (e : ObjectId) (u : Heap S)
    (out : Enumerate.Trace S) (j : ObjectId) (array : Object) : Prop where
  resolved : method f.service o enabled slots (.object self) h (materialize f host fill) =
    some (.normal i,t)
  fresh : h.node i = none
  installed : t.node i = some (result fill (f.keys host))
  literal : Enumerate.Created factory t ((locale :: expected).map spelling) e u
  enumerated : Enumerate.Enumerates (Enumerate.ordinary factory call box) u .names (.object i) out
  returned : out.result = .normal j
  created : Enumerate.Created factory u ((f.keys host).map spelling) j out.heap
  names : out.heap.node j = some array
  length : Arrays.lengthOf array = some ((f.keys host).length,true)
  present : ∃ n, Enumerate.ContainsAt array locale n
  loop : Loop array locale expected
  finalCounter : 1 + expected.length = (locale :: expected).length

theorem Ordered.execution {host expected} (ok : Ordered f host (locale :: expected))
    {slots : Slots} {self : ObjectId} (valid : slots self f.service.name = true)
    (h : Heap S) (fill : Payload) (o : Legacy.Ops S) (enabled : Bool)
    (factory : Arrays.Factory S) (call : Calls S) (box : Assign.Boxing S) :
    ∃ i t e u out j array,
      Execution f host fill o enabled slots self h factory call box expected i t e u out j array := by
  let target := result fill (f.keys host)
  let dest := h.allocate target
  have small : ((locale::expected).map spelling).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact Nat.le_trans ok.order.le ok.good.fits
  obtain ⟨e,u,made⟩ := Enumerate.create_small factory dest.2 small
  have literal := Enumerate.created made
  have node := h.node_allocate target
  obtain ⟨out,j,ran,done,actual⟩ := ok.good.names (literal.preserves node) factory call box
  obtain ⟨array,here,len,view⟩ := view_created actual
  have visits := (ok.order.hits ok.good.unique view).test
  refine ⟨dest.1,dest.2,e,u,out,j,array,?_,h.allocate_fresh target,node,literal,ran,done,
    actual,here,len,visits.1,visits.2,?_⟩
  · rw [accepted valid]; rfl
  · rw [Nat.add_comm]; rfl

end JsProof.Objects.Intl.ResultTable
