import Test262DateTableExample
import Test262AnnexMethods
import Test262Methods

/-! Date realm, extended by the Annex B functions and valueOf.
The names on the prototype are independent of the call site. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)

inductive Entry where
  | readYear | writeYear | value
  deriving Lean.ToExpr

def Entry.name : Entry → String
  | .readYear => "getYear"
  | .writeYear => "setYear"
  | .value => "valueOf"

def Entry.id : Entry → ObjectId
  | .readYear => 43
  | .writeYear => 44
  | .value => 45

def Entry.arity : Entry → Nat
  | .writeYear => 1
  | _ => 0

def Entry.request (m : Entry) : Properties.Statement :=
  ⟨["Date","prototype"],m.name,none,true,false,true⟩

def Entry.definition (m : Entry) : Properties.Method :=
  ⟨m.request.target,m.name,m.name,m.arity⟩

def Entry.methods : Entry → Properties.Table
  | .value => Properties.standard "Date"
  | _ => AnnexMethods.library "Date"

theorem registered (m : Entry) :
    JsProof.Test262.Properties.lookup m.methods m.request = some ⟨m.definition,.method⟩ := by
  cases m <;> rfl

def Entry.binding (m : Entry) : Key × Descriptor :=
  (key m.name,Properties.Site.descriptor ⟨m.definition,.method⟩ m.id)

def prototype : Objects.Object :=
  {prototype := some 7, properties :=
    [Entry.readYear.binding,Entry.writeYear.binding,Entry.value.binding] ++
      DateTable.Example.methods.properties}

def table : DateTable.Table :=
  let base := DateTable.Example.table
  ⟨{base.realm with calls := fun i =>
    base.realm.calls i || (i == 43 || i == 44 || i == 45)},base.fn⟩

def initial (extra : S) : World S :=
  ⟨⟨[TemporalBuiltin.Example.owner 1,prototype,{prototype := some 3},
    DateRealm.Example.box "call" 4,{},DateRealm.Example.box "constructor" 6,{}, {},{}] ++
    List.replicate 37 {prototype := some 3},extra⟩,fun _ => none⟩

theorem ordinary (m : Method) (listed : m.listed = true) :
    prototype.own (key m.name) = some (.data (.object (table.fn m)) true false true) := by
  cases m with
  | get u f | set u f => cases u <;> cases f <;> first | rfl | cases listed
  | _ => rfl

theorem ordinary_call (m : Method) (listed : m.listed = true) :
    table.realm.calls (table.fn m) = true := by
  change (DateTable.Example.table.realm.calls (DateTable.Example.function m) || _) = true
  rw [DateTable.Example.call m listed]
  rfl

structure Ready (w : World S) : Prop where
  base : DateTable.Ready table w
  slot : ∀ m : Entry, ValueSlot w.heap table.realm.proto m.name m.id
  fn : ∀ m : Entry, w.heap.node m.id = some {prototype := some table.realm.functionProto}

theorem ready (s : S) : Ready (initial s) := by
  refine ⟨⟨⟨⟨TemporalBuiltin.Example.owner 1,rfl,Object.own_put _ _ _⟩,
    ⟨prototype,rfl,ordinary .getTime rfl⟩,⟨{prototype := some 3},rfl,rfl,rfl⟩,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,
    rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    rfl,fun m h => ⟨prototype,rfl,ordinary m h⟩,ordinary_call⟩,?_,?_⟩
  · intro m; cases m <;> exact ⟨prototype,rfl,rfl⟩
  · intro m; cases m <;> rfl

variable {S : Type} {w t : World S} {i : ObjectId} {e : Epoch}

theorem Ready.preserved (pr : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨pr.base.preserved ext,fun m => DateRealm.keeps ext (pr.slot m),
    fun m => (ext.2 _ _ (pr.fn m)).1⟩

theorem Ready.objects (pr : Ready w) (same : t.heap.nodes = w.heap.nodes)
    (bare : t.internal table.realm.proto = none) : Ready t := by
  have eq (j : ObjectId) : t.heap.node j = w.heap.node j := by rw [Heap.node,Heap.node,same]
  refine ⟨pr.base.objects same bare,?_,fun m => (eq _).trans (pr.fn m)⟩
  intro m
  obtain ⟨o,node,slot⟩ := pr.slot m
  exact ⟨o,(eq _).trans node,slot⟩

theorem Ready.put (pr : Ready w) (ne : table.realm.proto ≠ i) (new : Epoch) :
    Ready (w.put i new) :=
  pr.objects rfl ((w.put_other ne _).trans pr.base.base.bare)

theorem callable (m : Entry) : table.realm.calls m.id = true := by cases m <;> rfl

def Invoked (m : Entry) (w : World S) (i : ObjectId) : Prop :=
  table.realm.calls m.id = true ∧ ∀ call, Get call w.heap i (key m.name) (.object i) 2
    (.normal (.object m.id),w.heap)

theorem Ready.invoked (pr : Ready w) (obj : DateRealm.Holds table.realm w i e)
    (m : Entry) : Invoked m w i := by
  obtain ⟨_,node,slot⟩ := pr.slot m
  exact ⟨callable m,fun _ => ⟨_,Search.parent obj.node rfl rfl (.own node slot),.data⟩⟩

end JsProof.Test262.AnnexDate
