import Test262BoxedReceiver
import ObjectDefineProperty

/-! A method can be copied to an extensible object, but [[Set]] and
Object.defineProperty create different descriptors. Neither operation
copies the original prototype's internal data slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.BoxedBrand
open Objects
open Values (Number)

inductive Mode where
  | assign | define
  deriving Repr, Lean.ToExpr, DecidableEq

/-- Only the receiver check is needed for borrowed Number.prototype.toString.
The continuation handles radix conversion and formatting on success. -/
inductive Borrowed where
  | ordinary (m : Method)
  | numberText
  deriving Repr, Lean.ToExpr

def Borrowed.family : Borrowed → Family
  | .ordinary m => m.family
  | .numberText => .number

def Borrowed.name : Borrowed → String
  | .ordinary m => m.name
  | .numberText => "toString"

def Borrowed.id : Borrowed → ObjectId
  | .ordinary m => m.id
  | .numberText => 10

theorem Borrowed.own (m : Borrowed) :
    (familyNode m.family).own (PrimitiveHome.key m.name) = some (link m.id) := by
  cases m with
  | ordinary m => exact BoxedBrand.own m
  | numberText => rfl

abbrev Format := Number → List Objects.Value → Objects.Completion Objects.Value

def Borrowed.call (m : Borrowed) (ss : Slots) (v : Objects.Value)
    (args : List Objects.Value) (format : Format) : Objects.Completion Objects.Value :=
  match m with
  | .ordinary f => invoke f ss v args
  | .numberText =>
    match unbox .number ss v with
    | some (.number n) => format n args
    | _ => .typeError

theorem Borrowed.rejected {m : Borrowed} {ss : Slots} {v : Objects.Value}
    (wrong : unbox m.family ss v = none) (args : List Objects.Value) (format : Format) :
    m.call ss v args format = .typeError := by
  cases m with
  | ordinary f => rw [call,invoke,show unbox f.family ss v = none from wrong]
  | numberText => rw [call,show unbox .number ss v = none from wrong]

structure Transfer where
  receiver : Receiver
  mode : Mode
  name : String
  method : Borrowed
  deriving Repr, Lean.ToExpr

def Transfer.key (x : Transfer) := PrimitiveHome.key x.name
def Transfer.value (x : Transfer) := Objects.Value.object x.method.id

def allowed (s : String) : Bool :=
  s == "valueOf" || s == "toString" ||
    (identifier s && (match bytes s with
      | 'm' :: 'y' :: _ | 'a' :: 'l' :: 'i' :: 'a' :: 's' :: _ => true
      | _ => false))

def Transfer.descriptor (x : Transfer) : Descriptor :=
  match x.mode with
  | .assign => .fresh x.value
  | .define => .data x.value false false false

def Transfer.literal (x : Transfer) : Object :=
  {prototype := some 0,properties := [(PrimitiveHome.key "value",.fresh x.value)]}

def Transfer.fields (x : Transfer) : Objects.Properties.Fields := {value := some x.value}

def Transfer.before (x : Transfer) (now : Number) : World :=
  match x.mode with
  | .assign => x.receiver.heap now
  | .define => ((x.receiver.heap now).allocate x.literal).2

def Transfer.after (x : Transfer) (now : Number) : World :=
  (x.before now).setNode freshId (x.receiver.node.put x.key x.descriptor)

def writable : Option (Option Found) → Bool
  | some none | some (some ⟨_,.data _ true ..⟩) => true
  | _ => false

def Transfer.valid (x : Transfer) :=
  (allowed x.name && x.receiver.valid) &&
    ((x.receiver.node.own x.key).isNone &&
      (x.mode == .define || writable (search (x.receiver.heap .posZero) freshId x.key 3)))

theorem transfer_cell (x : Transfer) (now : Number) :
    (x.before now).node freshId = some x.receiver.node := by
  rw [Transfer.before]
  cases x.mode
  · exact cell _ _
  · exact Heap.allocate_preserves (cell _ _) _

theorem transfer_frame (x : Transfer) (now : Number) :
    (x.after now).extra = (x.receiver.heap now).extra ∧
    ∀ i, i ≠ freshId → (x.after now).node i = (x.before now).node i := by
  refine ⟨?_,fun _ diff => Heap.node_setNode_other _ diff _⟩
  rw [Transfer.after,Transfer.before]
  cases x.mode <;> rfl

theorem assigned {x : Transfer} (valid : x.valid = true) (mode : x.mode = .assign)
    (now : Number) (call : Calls State) :
    Objects.Set call (x.before now) freshId x.key x.value (.object freshId) 3 (.normal true,x.after now) := by
  rw [Transfer.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,mode] at valid
  have missing := Option.isNone_iff_eq_none.mp valid.2.1
  have can : writable (search (x.receiver.heap now) freshId x.key 3) = true := valid.2.2
  rw [Transfer.after,Transfer.before,Transfer.descriptor,mode]
  have make : WriteData (x.receiver.heap now) x.key x.value (.object freshId)
      (.normal true,(x.receiver.heap now).setNode freshId (x.receiver.node.put x.key (.fresh x.value))) :=
    .create (cell _ _) missing rfl
  cases hit : search (x.receiver.heap now) freshId x.key 3 with
  | none => rw [hit] at can;cases can
  | some found =>
    rw [hit] at can
    refine ⟨_,search_iff.mpr hit,?_⟩
    cases found with
    | none => exact .absent make
    | some entry =>
      obtain ⟨id,d⟩ := entry
      cases d with
      | data _ w _ _ => cases w;cases can;exact .data make
      | accessor => cases can

theorem attributes {x : Transfer} (mode : x.mode = .define) (now : Number)
    (hooks : Objects.Properties.Hooks State) :
    Objects.Properties.toDescriptor hooks (x.before now) 2 (.object 22) =
      some (.normal x.fields,x.before now) := by
  rw [Transfer.before,mode];rfl

theorem defined {x : Transfer} (valid : x.valid = true) (mode : x.mode = .define)
    (now : Number) (hooks : Objects.Properties.Hooks State) :
    Objects.Properties.defineProperty .object hooks (x.before now) 2 (.object freshId) x.key
      (.object 22) = some (.normal (.object freshId),x.after now) := by
  rw [Objects.Properties.after_conversion (attributes mode now hooks)]
  rw [Transfer.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at valid
  have missing := Option.isNone_iff_eq_none.mp valid.2.1
  apply Objects.Properties.applyOne_iff.mpr
  rw [Transfer.after]
  refine .write (transfer_cell _ _) (Objects.Properties.define_iff.mp ?_)
  refine (Objects.Properties.create_iff missing).mpr ⟨rfl,rfl,?_⟩
  rw [Transfer.descriptor,mode];rfl

theorem installed (x : Transfer) (now : Number) :
    Reads (x.after now) freshId x.name x.method.id := by
  intro call
  refine ⟨_,.own (Heap.node_setNode (transfer_cell x now) _) (Object.own_put x.receiver.node x.key x.descriptor),?_⟩
  rw [Transfer.descriptor];cases x.mode <;> exact .data

theorem unchanged (x : Transfer) (now : Number) (m : Method) (args : List Objects.Value) :
    invoke m (x.after now).extra.slots (.object freshId) args =
      invoke m (x.receiver.heap .posZero).extra.slots (.object freshId) args := by
  rw [(transfer_frame x now).1,clock_free x.receiver now .posZero]

theorem source {h : World} (preserve : ∀ i o, initial.node i = some o → h.node i = some o)
    (m : Borrowed) :
    Reads h 1 m.family.name m.family.ctor ∧ Reads h m.family.ctor "prototype" m.family.proto ∧
    Reads h m.family.proto m.name m.id := by
  have keepGlobal := preserve 1 globalNode rfl
  have keepCtor := preserve m.family.ctor (constructorNode m.family.proto)
    (by cases m.family <;> rfl)
  exact ⟨fun _ => ⟨_,.own (d:=link m.family.ctor) keepGlobal (by cases m.family <;> rfl),.data⟩,
    fun _ => ⟨_,.own (d:=.data (.object m.family.proto) false false false) keepCtor rfl,.data⟩,
    fun _ => ⟨_,.own (preserve _ _ (home m.family)) (m.own),.data⟩⟩

theorem live (x : Transfer) (now : Number) :
    Reads (x.receiver.heap now) 1 x.method.family.name x.method.family.ctor ∧
    Reads (x.receiver.heap now) x.method.family.ctor "prototype" x.method.family.proto ∧
    Reads (x.receiver.heap now) x.method.family.proto x.method.name x.method.id :=
  source (fun _ _ => keeps _ _) _

end JsProof.Test262.BoxedBrand
