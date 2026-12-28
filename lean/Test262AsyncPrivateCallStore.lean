import Test262AsyncPrivateCallLex
import Test262PrivateGeneratorPrepare

/-!
Preserve the lexical constructor identity and distinguish private methods from fields holding asynchronous functions. Only public Classes.lookup walks prototypes. A private method is installed once per receiver before its constructor body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPrivateCall
open Values (Text Datum Number)
open Classes.DecimalKeys (splitBind)
open Classes.Elements (lineEnd block)
open Objects (Key ObjectId)
open Classes (Address Store findSlot install)
open Classes.PrivateGenerator (Table dispatch)

def units (s : String) := (bytes s).map Char.toNat
def key (s : String) := Key.string (units s)

structure World where
  heap : Store
  owner : ObjectId
  proto : ObjectId
  bridge : ObjectId
  shared : Option ObjectId
  -- Classes.Slot.field stores primitives. Keep object-valued fields in
  -- a disjoint table with identical lexical addresses.
  fields : List (Address × ObjectId) := []

def World.address (w : World) (obj : ObjectId) := Address.mk obj w.owner "m"

def privateGet (w : World) (a : Address) : Objects.Completion ObjectId :=
  match findSlot w.heap a,Classes.lookup a w.fields with
  | some (.method fn),none | none,some fn => .normal fn
  | _,_ => .typeError

theorem missing {w a} (method : findSlot w.heap a = none) (field : Classes.lookup a w.fields = none) :
    privateGet w a = .typeError := by rw [privateGet,method,field]

theorem private_no_parent (w : World) (a : Address) (objs : List Objects.Object) :
    privateGet {w with heap := {w.heap with nodes := objs}} a = privateGet w a := rfl

def attach (w : World) (obj fn : ObjectId) (method : Bool) : Option World :=
  let a := w.address obj
  match Classes.lookup a w.fields with
  | some _ => none
  | none =>
    if method then
      match install w.heap a (.method fn) with
      | (.normal (),h) => some {w with heap := h}
      | _ => none
    else
      match findSlot w.heap a with
      | some _ => none
      | none => some {w with fields := (a,fn)::w.fields}

theorem attached {w obj fn method next} (ok : attach w obj fn method = some next) :
    let a := w.address obj
    next.owner = w.owner ∧ next.heap.nodes = w.heap.nodes ∧
      privateGet w a = .typeError ∧ privateGet next a = .normal fn ∧
      ∀ b, b ≠ a → privateGet next b = privateGet w b := by
  cases field : Classes.lookup (w.address obj) w.fields with
  | some v => simp only [attach,field] at ok; cases ok
  | none =>
    cases found : findSlot w.heap (w.address obj) with
    | some v =>
      cases method <;> simp only [attach,field,install,found,Bool.false_eq_true,ite_false,ite_true] at ok
      all_goals cases ok
    | none =>
      cases method with
      | true =>
        simp only [attach,field,install,found,ite_true] at ok
        cases ok
        refine ⟨rfl,rfl,missing found field,?_,?_⟩
        · simp only [privateGet,Classes.find_put,field]
        · intro b ne
          simp only [privateGet,Classes.find_other _ ne]
      | false =>
        simp only [attach,field,found,Bool.false_eq_true,ite_false] at ok
        cases ok
        refine ⟨rfl,rfl,missing found field,?_,?_⟩
        · simp only [privateGet,found,Classes.lookup,ite_true]
        · intro b ne
          simp only [privateGet,Classes.lookup,ite_eq_right ne]

def allocateFunction (h : Store) : ObjectId × Store :=
  h.allocate (({} : Objects.Object).put (key "name")
    (.data (.primitive (.text (units "#m"))) false false true))

theorem function_name (h : Store) :
    let (id,next) := allocateFunction h
    h.node id = none ∧
    ∃ o, next.node id = some o ∧ o.own (key "name") =
      some (.data (.primitive (.text (units "#m"))) false false true) := by
  dsimp only [allocateFunction]
  exact ⟨Objects.Heap.allocate_fresh ..,_,Objects.Heap.node_allocate ..,Objects.Object.own_put ..⟩

def start (method : Bool) : Option World := do
  let (c,h) ← Classes.links Classes.empty none
  let (bridge,h) := h.allocate {}
  let access : Objects.Descriptor := if method then .accessor (some bridge) none false true
    else .data (.object bridge) true false true
  let h ← Classes.define h c.proto (if method then "ref" else "method") access
  let (shared,h) := if method then
      let (fn,after) := allocateFunction h
      (some fn,after)
    else (none,h)
  pure ⟨h,c.ctor,c.proto,bridge,shared,[]⟩

def create (w : World) : Option (ObjectId × World) := do
  let (o,h) := w.heap.allocate {prototype := some w.proto}
  let (fn,h) := match w.shared with
    | some f => (f,h)
    | none => allocateFunction h
  let next ← attach {w with heap := h} o fn w.shared.isSome
  pure (o,next)

def World.table (w : World) : Table :=
  { getters := [(w.bridge,⟨w.owner,"m"⟩)] }

def inherited (w : World) (obj : ObjectId) :=
  Objects.get (dispatch w.table) w.heap obj (key "ref") (.object obj) 2

def invisible (w : World) (obj : ObjectId) : Bool :=
  match w.heap.node obj with
  | none => false
  | some o => (o.own (key "#m")).isNone &&
      (match Objects.search w.heap obj (key "#m") 2 with | some none => true | _ => false)

end JsProof.Test262.AsyncPrivateCall
