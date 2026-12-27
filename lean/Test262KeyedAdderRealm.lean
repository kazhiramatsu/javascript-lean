import Test262KeyedAdderRead

/-!
Project the unmodified Array iterator and Function.prototype.call into
the keyed realm. Wrapper bodies expose calls through counters, arrays of
records or values. Only these observations of the log arrays are admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedAdder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf Item Initial Source)
open KeyedConstructor (ErrorName)
open Keyed.Constructor (Context Origin End)
open ObjectBox (World)

def arrayValues := KeyedTable.realm.nodes.length
def iteratorNext := arrayValues + 1
def iteratorPrototype := arrayValues + 2

def iteratorProto : Object :=
  KeyedTable.object.put Keyed.Constructor.nextKey (ClassDefinition.method iteratorNext)

def realm : World :=
  let (_,u) := KeyedTable.realm.allocate (ObjectBox.functionObject 0)
  let (_,t) := u.allocate (ObjectBox.functionObject 0)
  let (_,h) := t.allocate iteratorProto
  h.setNode ObjectBox.Brand.array.prototype
    ((ObjectBox.prototype .array).put KeyedConstructor.iteratorKey
      (ClassDefinition.method arrayValues))

structure Row where
  monitor : Monitor
  receiver : ObjectId
  k : V
  v : V

structure Logs where
  buffers : List String := []
  counter : Option Nat := none
  results : List Row := []
  receivers : List ObjectId := []
  added : List V := []

def Logs.ready (g : Logs) : Monitor → Bool
  | .counter => g.counter.isSome
  | .entries => g.buffers.contains "results"
  | .pairs => g.buffers.contains "results" && g.buffers.contains "_this" && g.counter.isSome
  | .values => g.buffers.contains "added"

def Logs.record (g : Logs) (r : Row) : Logs :=
  match r.monitor with
  | .counter => {g with counter := g.counter.map Nat.succ}
  | .entries => {g with results := g.results ++ [r]}
  | .pairs =>
    {g with
      counter := g.counter.map Nat.succ
      results := g.results ++ [r]
      receivers := g.receivers ++ [r.receiver]}
  | .values => {g with added := g.added ++ [r.k]}

inductive Hook where
  | getter (fn : ObjectId) (e : ErrorName)
  | wrap (fn : ObjectId) (m : Wrapper)

def Hook.id : Hook → ObjectId
  | .getter fn _ | .wrap fn _ => fn

structure Report where
  phase : Origin
  receiver : ObjectId
  attempted : Nat
  yielding : Nat
  stored : Keyed.Table
  pulls : Nat

structure State where
  env : KeyedTable.State := {heap := realm}
  hook : Option Hook := none
  user : Bool := false
  input : Option (ObjectId × Nat) := none
  logs : Logs := {}
  history : List Report := []

def State.setHeap (s : State) (h : World) := {s with env := {s.env with heap := h}}

def native (b : Brand) := KeyedTable.fn b (KeyedTable.adder b)

def supports (s : State) : ErrorName → Bool
  | .user => s.user
  | _ => true

def remember (s : State) (x : String) (b : Brand) : Option State := do
  guard (ObjectBox.lookup s.env.heap x).isNone
  let h := s.env.heap
  let v ← ObjectBox.read h (KeyedTable.proto b) (KeyedConstructor.methodKey b)
  guard (decide (v = .object (native b)))
  return s.setHeap (ObjectBox.put h x v)

def verified (s : State) (x : String) (b : Brand) : Option Unit := do
  let v ← ObjectBox.lookup s.env.heap x
  guard (decide (v = .object (native b)))
  KeyedTable.verifyRead s.env.heap (native b) (key "call") (.object KeyedTable.callId)

def Verified (s : State) (x : String) (b : Brand) :=
  ObjectBox.lookup s.env.heap x = some (.object (native b)) ∧
    ClassBoxed.Data s.env.heap (native b) (key "call") (.object KeyedTable.callId)

def write (h : World) (b : Brand) (v : V) :=
  KeyedConstructor.patch h (KeyedTable.proto b) (KeyedConstructor.methodKey b) v

def update (s : State) (b : Brand) : Change → Option State
  | .null => do
    let h ← write s.env.heap b (.primitive .null)
    return s.setHeap h
  | .getter e => do
    guard (s.hook.isNone && supports s e)
    let (fn,t) := s.env.heap.allocate (ObjectBox.functionObject 0)
    let h ← ClassBuild.define t (KeyedTable.proto b) (KeyedConstructor.methodKey b)
      (.accessor (some fn) none false true)
    return {(s.setHeap h) with hook := some (.getter fn e)}
  | .wrap m => do
    guard (s.hook.isNone && s.logs.ready m.monitor)
    verified s m.original b
    let arity := match m.monitor with | .pairs | .entries => 2 | _ => 1
    let (fn,t) := s.env.heap.allocate (ObjectBox.functionObject arity)
    let h ← write t b (.object fn)
    return {(s.setHeap h) with hook := some (.wrap fn m)}
  | .restore x => do
    verified s x b
    let h ← write s.env.heap b (.object (native b))
    return s.setHeap h

theorem verified_iff {s : State} {x : String} {b : Brand} :
    verified s x b = some () ↔ Verified s x b := by
  constructor
  · intro ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨_,valid,tail⟩ := unpack ok
    cases of_decide_eq_true (guarded valid)
    exact ⟨found,KeyedTable.verify_iff.mp tail⟩
  · rintro ⟨hit,read⟩
    exact repack hit (repack (x := ()) (by rw [decide_eq_true rfl];rfl)
      (KeyedTable.verify_iff.mpr read))

theorem wrap_captured {s t : State} {m : Wrapper} {b : Brand}
    (ok : update s b (.wrap m) = some t) : Verified s m.original b ∧ s.logs.ready m.monitor = true := by
  obtain ⟨_,ready,rest⟩ := unpack ok
  obtain ⟨⟨⟩,check,_⟩ := unpack rest
  exact ⟨verified_iff.mp check,(Bool.and_eq_true_iff.mp (guarded ready)).2⟩

theorem iteratorMethod :
    ObjectBox.read realm ObjectBox.Brand.array.prototype KeyedConstructor.iteratorKey =
      some (.object arrayValues) := by rfl

theorem noReturn :
    ObjectBox.read realm iteratorPrototype Assignment.Closing.returnKey = some .undef := by rfl
end JsProof.Test262.KeyedAdder
