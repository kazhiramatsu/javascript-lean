import Test262ForwardSyntax

/-! All methods are installed on the same ordinary Array prototype.
The receiver is the final, still-identical arguments object. No method
reconstructs that receiver from the original input list. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.ForwardScripts
open Objects Values

def searchName : ArraySearch.Method → String
  | .indexOf => "indexOf"
  | .lastIndexOf => "lastIndexOf"
  | .includes => "includes"

def searchSlot : ArraySearch.Method → ObjectId
  | .indexOf => FrameScripts.initial.nodes.length
  | .lastIndexOf => FrameScripts.initial.nodes.length + 1
  | .includes => FrameScripts.initial.nodes.length + 2

def searchKey (m : ArraySearch.Method) : Key := .string (Assignments.ascii (searchName m))

def initial : Realm :=
  let h := FrameScripts.initial
  let a := (h.node ArrayScripts.arrayProto).getD {}
  let methods : List ArraySearch.Method := [.indexOf,.lastIndexOf,.includes]
  let props := methods.map (fun m => (searchKey m,
    Descriptor.data (.object (searchSlot m)) true false true))
  let t := h.setNode ArrayScripts.arrayProto {a with properties := props ++ a.properties}
  {t with nodes := t.nodes ++ methods.map (fun _ => CallbackScripts.routine 1)}

theorem search_intrinsic (m : ArraySearch.Method) :
    Constructors.Binds (Properties.standard "Array")
      ["Array","prototype",searchName m] ⟨["Array","prototype"],searchName m,searchName m,1⟩ := by
  cases m <;> rfl

set_option maxHeartbeats 1200000 in
theorem search_installed (m : ArraySearch.Method) :
    FrameScripts.read initial ArrayScripts.arrayProto (searchKey m) =
      some (.object (searchSlot m)) ∧ initial.node (searchSlot m) = some (CallbackScripts.routine 1) := by
  cases m <;> exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1700000 in
theorem callbacks_installed (m : ArrayCallback.Method) :
    FrameScripts.read initial ArrayScripts.arrayProto (FrameScripts.key m) =
      some (.object (FrameScripts.slot m)) ∧
    initial.node (FrameScripts.slot m) = some (CallbackScripts.routine 1) := by
  cases m <;> exact ⟨rfl,rfl⟩

def Operand.eval (m : ArgumentScripts.Frame) (h : Realm) : Operand → Option V
  | .scalar s => DescriptorScripts.scalarValue s
  | .parameter name => DescriptorScripts.lookup m.heap name
  | .outer name => FrameScripts.lookup h name
  | .argument i => FrameScripts.read h m.id (Assign.indexKey i)

def Method.key : Method → Key
  | .callback m .. => FrameScripts.key m
  | .search m .. => searchKey m

def Method.slot : Method → ObjectId
  | .callback m .. => FrameScripts.slot m
  | .search m .. => searchSlot m

inductive Work where
  | callback (fn : FrameScripts.Closure) (method : ArrayCallback.Method) (extra : Option V)
  | search (method : ArraySearch.Method) (needle : V)

def Method.resolve (functions : FrameScripts.Table) (m : ArgumentScripts.Frame) (h : Realm)
    (which : Method) : Option Work := do
  let fn ← FrameScripts.read h ArrayScripts.arrayProto which.key
  guard (fn = .object which.slot)
  match which with
  | .callback method name extra =>
    let (_,closure) ← functions.find? (fun p => p.1 == name)
    let actual ← FrameScripts.lookup h name
    guard (actual = .object closure.id)
    let value ← match extra with
      | none => pure none
      | some item => do pure (some (← item.eval m h))
    guard (method.folds || FrameScripts.supportedThis (value.getD .undef))
    return .callback closure method value
  | .search method needle => return .search method (← needle.eval m h)

def Work.run (strict : Bool) (h : Realm) (i : ObjectId) : Work → Option (Outcome State V)
  | .callback fn method extra =>
    ArrayCallback.invoke (FrameScripts.ops strict fn) h
      ⟨method,.object i,.object fn.id,extra⟩ SearchScripts.budget
  | .search method needle =>
    ArraySearch.invoke FrameScripts.base h ⟨method,.object i,needle,none⟩ SearchScripts.budget

inductive Dispatch (strict : Bool) (h : Realm) (i : ObjectId) : Work → Outcome State V → Prop
  | callback {fn : FrameScripts.Closure} {tr : ArrayCallback.Trail State} :
      ArrayCallback.Executes (FrameScripts.ops strict fn) h
        ⟨method,.object i,.object fn.id,extra⟩ tr →
      tr.events.length ≤ SearchScripts.budget →
      Dispatch strict h i (.callback fn method extra) (tr.result,tr.heap)
  | search {tr : ArraySearch.Trail State} :
      ArraySearch.Searches FrameScripts.base h ⟨method,.object i,needle,none⟩ tr →
      tr.keys.length ≤ SearchScripts.budget →
      Dispatch strict h i (.search method needle) (tr.result.map (ArraySearch.answer method),tr.heap)

def Method.run (strict : Bool) (functions : FrameScripts.Table) (m : ArgumentScripts.Frame)
    (h : Realm) (which : Method) : Option (Outcome State V) :=
  (which.resolve functions m h).bind (Work.run strict h m.id)

def Invoked (strict : Bool) (functions : FrameScripts.Table) (m : ArgumentScripts.Frame)
    (h : Realm) (which : Method) (result : Outcome State V) : Prop :=
  ∃ work, which.resolve functions m h = some work ∧ Dispatch strict h m.id work result

variable {strict : Bool} {h : Realm} {i : ObjectId} {work : Work} {result : Outcome State V}
  {m : ArgumentScripts.Frame} {functions : FrameScripts.Table} {which : Method}

theorem dispatch_iff : work.run strict h i = some result ↔ Dispatch strict h i work result := by
  constructor
  · intro hit
    cases work with
    | callback =>
      obtain ⟨_,ran,room,rfl⟩ := ArrayCallback.invoke_iff.mp hit
      exact .callback ran room
    | search =>
      obtain ⟨_,ran,room,rfl⟩ := ArraySearch.invoke_iff.mp hit
      exact .search ran room
  · intro reached
    cases reached with
    | callback ran room => exact ArrayCallback.invoke_iff.mpr ⟨_,ran,room,rfl⟩
    | search ran room => exact ArraySearch.invoke_iff.mpr ⟨_,ran,room,rfl⟩

theorem invoke_iff :
    which.run strict functions m h = some result ↔ Invoked strict functions m h which result := by
  rw [Method.run,Assign.bind_some_iff]
  exact ⟨fun ⟨_,ready,done⟩ => ⟨_,ready,dispatch_iff.mp done⟩,
    fun ⟨_,ready,done⟩ => ⟨_,ready,dispatch_iff.mpr done⟩⟩

theorem Invoked.identity (ok : Invoked strict functions m h which result) (call : Calls State) :
    get call h ArrayScripts.arrayProto which.key (.object ArrayScripts.arrayProto) h.nodes.length =
      some (.normal (.object which.slot),h) := by
  obtain ⟨_,found,_⟩ := ok
  obtain ⟨val,read,more⟩ := Assign.bind_some_iff.mp found
  obtain ⟨_,accepted,_⟩ := Assign.bind_some_iff.mp more
  have same : val = .object which.slot := by
    by_cases eq : val = .object which.slot
    · exact eq
    · unfold guard at accepted
      rw [ite_eq_right eq] at accepted
      cases accepted
  subst val
  exact FrameScripts.read_get read call

theorem Invoked.unique {other : Outcome State V}
    (one : Invoked strict functions m h which result)
    (two : Invoked strict functions m h which other) : result = other :=
  Option.some.inj ((invoke_iff.mpr one).symm.trans (invoke_iff.mpr two))

end JsProof.Test262.ForwardScripts
