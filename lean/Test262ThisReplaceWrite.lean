import Test262ThisNest
import Test262StringCallbackRealm
import ObjectStringCallbackRest

/-!
The replace callback assigns to a mutable Script var. The ordinary Set operation preserves its attributes. Readback returns precisely the ordinary this binding and all other nodes retain their prior state. The ignored rest of the global object is outside the admitted reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisReplace
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (V)
open Objects (Object ObjectId Descriptor Heap)
open JsProof.Objects.Strings
open StringScripts (State World getter)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

def global : ObjectId := 23
def fn : ObjectId := 24
def root : V := .object global
def k := key "x"
def cell (v : V) : Descriptor := .data v true true false
def owner := StringScripts.proto 0 [(k,cell (num 3))]

def initial : World :=
  let h := StringScripts.initial
  { h with nodes := h.nodes ++ [owner,{}] }

def read (h : World) := Objects.get getter h global k root 1

theorem before : initial.node global = some owner ∧ initial.node fn = some {} ∧
    read initial = some (.normal (num 3),initial) := ⟨rfl,rfl,rfl⟩

def receiver (mode : Bool) : V := CallbackLog.bindThis mode global

theorem bind (mode : Bool) (h : World) (boxes : Objects.Assign.Boxing State) :
    Objects.ArrayCallback.BindsThis boxes global h mode .undef (receiver mode) h := by
  cases mode
  · exact .undef
  · exact .exactValue

def write (h : World) (v : V) := Objects.set getter h global k v root 1

theorem write_own {h : World} (n : h.node global = some o) (d : o.own k = some (cell old))
    (v : V) :
    write h v = some (.normal true,h.setNode global (o.put k (cell v))) := by
  rw [write,Objects.set,Objects.search,n]
  dsimp only
  rw [d]
  change Objects.writeData h k v root = _
  unfold Objects.writeData root
  dsimp only
  rw [n]
  dsimp only
  rw [Objects.Object.replacement,d]
  rfl

theorem read_own {h : World} (n : h.node global = some o) (d : o.own k = some (cell value)) :
    read h = some (.normal value,h) := by
  rw [read,Objects.get,Objects.search,n]
  dsimp only
  rw [d]
  rfl

structure Changed (h : World) (strict : Bool) (t : World) : Prop where
  old : Objects.Get getter h global k root 1 (.normal (num 3),h)
  write : Objects.Set getter h global k (receiver strict) root 1 (.normal true,t)
  now : Objects.Get getter t global k root 1 (.normal (receiver strict),t)
  attributes : ∃ o, t.node global = some o ∧ o.own k = some (cell (receiver strict))
  frame : ∀ j, j ≠ global → t.node j = h.node j
  other : t.extra = h.extra

def text (s : Text) : V := .primitive (.text s)

/-- Refuse a missing or uninitialized global binding. Only an own,
writable global data property is supported. -/
def callback (strict : Bool) (replacement : Text) : StringCallback.Callback :=
  fun h _ => do
    let o ← h.node global
    if o.own k = some (cell (num 3)) then
      let (.normal true,t) ← write h (receiver strict) | none
      some (.normal (text replacement),t)
    else none

theorem callback_effect (ok : callback strict replacement h args = some (.normal v,t)) :
    v = text replacement ∧ Changed h strict t := by
  obtain ⟨o,n,ok⟩ := unpack ok
  split at ok
  next own =>
    have wrote := write_own n own (receiver strict)
    rw [wrote] at ok
    cases ok
    have new := Heap.node_setNode n (o.put k (cell (receiver strict)))
    have field := o.own_put k (cell (receiver strict))
    exact ⟨rfl,Objects.get_iff.mpr (read_own n own),Objects.set_iff.mpr wrote,
      Objects.get_iff.mpr (read_own new field),⟨_,new,field⟩,
      fun _ ne => Heap.node_setNode_other h ne _,rfl⟩
  next => cases ok

end JsProof.Test262.ThisReplace
