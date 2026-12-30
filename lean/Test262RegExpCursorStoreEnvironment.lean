import Test262RegExpSymbolCall
import Test262RegExpIndexCounter

/-! The literal object, its valueOf closure and the regular expression
all have fresh, distinct identities. All five var bindings exist before
initializing the captured flag. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpCursorStore
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpExecArguments (read Saw saw)
open RegExpLiveCursor (place Placed placed safe)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open StringFlags (prototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open IntrinsicOwn (getOwnDescriptor Fresh)
open RegExpSymbolCall (initial binding)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpSyntax (Literal)

structure Header where
  names : RegExpSymbolCall.Names
  flag : String
  box : String
  initialFlag : Bool
  update : Bool
  returned : Nat
  source : Literal
  deriving Lean.ToExpr

structure Frame where
  receiver : ObjectId
  closure : ObjectId
  rx : Context

def flagValue (x : Bool) := Objects.Value.primitive (.flag x)
def number (n : Nat) := Objects.Value.primitive (.number (.ofNat n))
def holder (j : ObjectId) := (proto 0).put Conversion.valueOfKey (.fresh (.object j))
def fn := proto functionPrototype

def build (p : Header) (h : World) : Option (Frame × World) := do
  let (i,u) := h.allocate (proto 0)
  let (j,t) := u.allocate fn
  let z ← place (t.setNode i (holder j)) p.box (.object i)
  let (rx,w) := RegExpCursor.create p.source z
  let y ← place w p.names.rx (.object rx.id)
  return (⟨i,j,rx⟩,y)

def Header.vars (p : Header) := [p.flag,p.box,p.names.rx,p.names.desc,p.names.answer]

def declare : World → List String → Option World
  | h,[] => some h
  | h,n::ns => do declare (← GlobalVar.introduce globalId h (key n)) ns

inductive Declared (mode : Bool) : World → List String → World → Prop where
  | done : Declared mode h [] h
  | more : GlobalVar.Introduced globalId mode h (key n) t → Declared mode t ns u →
      Declared mode h (n::ns) u

theorem declared (ok : declare h names = some u) (mode : Bool) : Declared mode h names u := by
  induction names generalizing h with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (GlobalVar.introduced one mode) (ih rest)

def setup (p : Header) : Option (Frame × World) := do
  let t ← declare initial p.vars
  let z ← place t p.flag (flagValue p.initialFlag)
  build p z

def Built (p : Header) (h : World) (f : Frame) (out : World) :=
  ∃ u t z w, h.allocate (proto 0) = (f.receiver,u) ∧
    u.allocate fn = (f.closure,t) ∧
    h.node f.receiver = none ∧ u.node f.receiver = some (proto 0) ∧
    u.node f.closure = none ∧ t.node f.closure = some fn ∧ f.closure ≠ f.receiver ∧
    (holder f.closure).own Conversion.valueOfKey = some (.fresh (.object f.closure)) ∧
    (t.setNode f.receiver (holder f.closure)).node f.receiver = some (holder f.closure) ∧
    Placed (t.setNode f.receiver (holder f.closure)) p.box (.object f.receiver) z ∧
    RegExpCursor.create p.source z = (f.rx,w) ∧ z.node f.rx.id = none ∧
    w.node f.rx.id = some StringFlags.literal ∧ f.rx.code = p.source.code ∧
    Placed w p.names.rx (.object f.rx.id) out

theorem built (ok : build p h = some (f,out)) : Built p h f out := by
  obtain ⟨z,box,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,rx,done⟩ := Assign.bind_some_iff.mp next
  cases done
  have fresh := RegExpCursor.allocated p.source z
  have obj := h.node_allocate (proto 0)
  let u := (h.allocate (proto 0)).2
  have free := u.allocate_fresh fn
  have neq : (u.allocate fn).1 ≠ (h.allocate (proto 0)).1 := by
    intro eq
    rw [eq] at free
    cases (obj.symm.trans free)
  exact ⟨_,_,_,_,rfl,rfl,h.allocate_fresh (proto 0),obj,free,u.node_allocate fn,
    neq,Object.own_put _ _ _,Heap.node_setNode (Heap.allocate_preserves obj fn) _,
    placed box,rfl,fresh.1,fresh.2.1,fresh.2.2,placed rx⟩

def Started (p : Header) (f : Frame) (out : World) :=
  ∃ t z, (∀ mode, Declared mode initial p.vars t) ∧
    Placed t p.flag (flagValue p.initialFlag) z ∧ Built p z f out

theorem started (ok : setup p = some (f,out)) : Started p f out := by
  obtain ⟨t,bindings,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨z,write,made⟩ := Assign.bind_some_iff.mp tail
  exact ⟨t,z,declared bindings,placed write,built made⟩

end JsProof.Test262.RegExpCursorStore
