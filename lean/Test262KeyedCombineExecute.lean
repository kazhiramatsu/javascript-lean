import Test262KeyedCombineNativeLaws

/-!
Native has reads the original collection. The iterator cursor is a fresh,
private piece of state. The fast path checks the real inherited next method
and the absence of return on the intrinsic iterator before closing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Brand Binding Ctor Initial)

abbrev Cursor := Keyed.Cursor
abbrev Answer := Keyed.Combine.Answer

def has (s : State) (n : Native) (cur : Cursor) (k : V) : Option (Bool × Cursor) := do
  let some ⟨.normal (.primitive (.flag b)),_⟩ :=
      Keyed.run s.reg n.other.kind n.recd.collection n.other.entries (.has k) | none
  return (b,cur)

def keys (s : State) (n : Native) : Option Cursor := do
  KeyedTable.verifyRead s.heap (KeyedIterator.iterProto n.other.kind) (key "next")
    (.object (KeyedIterator.nextId n.other.kind))
  return .openAt 0

def pull (n : Native) (cur : Cursor) : Option (Option V × Cursor) :=
  match Keyed.advance n.other.entries cur with
  | .done => some (none,.closed)
  | .yield e j => some (some e.key,.openAt j)

def close (s : State) (n : Native) (cur : Cursor) : Option Cursor := do
  KeyedTable.verifyRead s.heap (KeyedIterator.iterProto n.other.kind) (key "return") .undef
  return cur

def nativeHooks (s : State) (n : Native) : Keyed.Combine.Hooks Cursor :=
  ⟨fun _ => n.self,has s n,fun _ => keys s n,pull n,close s n⟩

def make (s : State) : Answer → V × State
  | .truth b => (flag b,s)
  | .built data =>
    let (i,h) := s.heap.allocate (Boxing.blank (KeyedTable.proto .set))
    (.object i,KeyedTable.State.save {s with heap := h} i .set data)

def combine (s : State) (c : Call) : Option (V × State) := do
  let (i,j) ← resolve s c
  let n ← native s i j
  let (result,_) ← Keyed.Combine.run (nativeHooks s n) c.op 132 .closed (.start n.recd.size)
  return make s result

def Combined (s : State) (c : Call) (v : V) (t : State) :=
  ∃ i j n result last, Resolved s c i j ∧ Prepared s i j n ∧
    Keyed.Combine.Runs (nativeHooks s n) c.op .closed (.start n.recd.size) result last ∧
    make s result = (v,t)

variable {s t : State} {c : Call} {n : Native} {v : V} {cur last : Cursor}
  {b : Bool} {i j : ObjectId} {xs : Keyed.Table}

theorem has_method (ok : has s n cur v = some (b,last)) :
    Keyed.Executes s.reg n.other.kind n.recd.collection n.other.entries (.has v)
      ⟨.normal (flag b),n.other.entries⟩ ∧ last = cur := by
  unfold has at ok
  rw [Keyed.run] at ok
  cases ok;exact ⟨Keyed.run_iff.mp rfl,rfl⟩

theorem opened (ok : keys s n = some cur) :
    ClassBoxed.Data s.heap (KeyedIterator.iterProto n.other.kind) (key "next")
      (.object (KeyedIterator.nextId n.other.kind)) ∧ cur = .openAt 0 := by
  obtain ⟨_,read,done⟩ := unpack ok
  cases done;exact ⟨KeyedTable.verify_iff.mp read,rfl⟩

theorem pulled (ok : pull n cur = some (some v,last)) :
    ∃ e j, Keyed.Advanced n.other.entries cur (.yield e j) ∧ v = e.key ∧ last = .openAt j := by
  unfold pull at ok
  cases hit : Keyed.advance n.other.entries cur <;> rw [hit] at ok <;> cases ok
  exact ⟨_,_,Keyed.advance_iff.mp hit,rfl,rfl⟩

theorem exhausted (ok : pull n cur = some (none,last)) :
    Keyed.Advanced n.other.entries cur .done ∧ last = .closed := by
  unfold pull at ok
  cases hit : Keyed.advance n.other.entries cur <;> rw [hit] at ok <;> cases ok
  exact ⟨Keyed.advance_iff.mp hit,rfl⟩

theorem closed (ok : close s n cur = some last) :
    ClassBoxed.Data s.heap (KeyedIterator.iterProto n.other.kind) (key "return") .undef ∧
      last = cur := by
  obtain ⟨_,read,done⟩ := unpack ok
  cases done;exact ⟨KeyedTable.verify_iff.mp read,rfl⟩

theorem combine_sound (ok : combine s c = some (v,t)) : Combined s c v t := by
  obtain ⟨⟨_,_⟩,found,ok⟩ := unpack ok
  obtain ⟨_,setup,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
  exact ⟨_,_,_,_,_,resolve_iff.mp found,native_iff.mp setup,
    Keyed.Combine.run_sound ran,Option.some.inj done⟩

theorem make_fresh (ok : make s (.built xs) = (.object i,t)) :
    i = s.heap.nodes.length ∧ t.table i = some ⟨.set,xs⟩ ∧
    t.heap.node i = some (Boxing.blank (KeyedTable.proto .set)) ∧
    t.heap.extra = s.heap.extra := by
  cases ok
  refine ⟨rfl,KeyedTable.saved _ _ _ _,?_,rfl⟩
  exact Heap.node_allocate _ _

theorem Combined.quiet (ok : Combined s c v t) :
    t.heap.extra = s.heap.extra ∧ t.cls = s.cls ∧ t.consts = s.consts := by
  obtain ⟨_,_,_,answer,_,_,_,_,done⟩ := ok
  cases answer <;> cases done <;> exact ⟨rfl,rfl,rfl⟩

theorem Combined.valid (ok : Combined s c v t)
    (valid : ∀ j ys, s.table j = some ⟨.set,ys⟩ → Keyed.Valid s.reg .set ys)
    (obj : v = .object i) :
    i = s.heap.nodes.length ∧ ∃ ys, t.table i = some ⟨.set,ys⟩ ∧ Keyed.Valid t.reg .set ys := by
  obtain ⟨_,_,n,answer,_,_,setup,ran,done⟩ := ok
  have start := valid _ _ setup.1
  have ok := ran.valid (reg := s.reg) start (fun _ _ => start)
  subst v
  cases answer with
  | truth _ => cases done
  | built xs =>
    cases done
    exact ⟨rfl,_,KeyedTable.saved _ _ _ _,ok⟩

theorem Combined.preserves {old : Object} (ok : Combined s c v t) (before : s.heap.node j = some old) :
    t.table j = s.table j ∧ t.heap.node j = s.heap.node j := by
  obtain ⟨_,_,_,answer,_,_,_,_,done⟩ := ok
  cases answer with
  | truth _ => cases done;exact ⟨rfl,rfl⟩
  | built xs =>
    cases done
    have neq : s.heap.nodes.length ≠ j := by
      intro eq
      subst j
      have fresh : s.heap.node s.heap.nodes.length = none := s.heap.allocate_fresh old
      rw [fresh] at before;cases before
    refine ⟨KeyedTable.other_saved _ _ _ _ _ neq,?_⟩
    exact (Heap.allocate_preserves before _).trans before.symm
end JsProof.Test262.KeyedCombine
