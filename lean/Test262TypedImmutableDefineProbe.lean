import Test262TypedImmutableDefineMessage
import Test262TypedImmutableDefineConvert

/-!
The starting descriptor is taken from the byte-level snapshot.
Every event obtains that same descriptor and preserves the heap.
Reflect reports the internal Boolean. Object uses DefinePropertyOrThrow
and the bad path checks precisely TypeError. The helper's comparisons
are on fresh four-field data records with equal primitive fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection World)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open TypedImmutableGate (full Prepared Converted build prepare)
open Objects.Properties (Fields)
open Assign (indexKey)
open Assignments (ascii)
open TypedImmutableIndex (frozen)

open TypedArrayResize (format)
open TypedImmutableIndex (own own_numeric locked_definition define)

structure Start (locked : Protection) (a : Snapshot) (b : Bool) : Prop where
  valid : Valid a.record (.ofNat 0) 0
  lock : locked a.record.view.buffer = true
  cell : a.value 0 = zero b

def readBack (locked : Protection) (a : Snapshot) (b : Bool) :=
  ∀ (S : Type) (h : Heap S), own locked a h (indexKey 0) = some (some (frozen (zero b)))

variable {locked : Protection} {a : Snapshot} {b : Bool} {s : Text}
  {e : Element} {xs : Column} {le : Bool} {w : World}

theorem start (ready : Prepared e le xs w)
    (value : atIndex xs 0 = some (scalar e 0)) :
    Start w.locked ⟨full e xs.length 1,le,w.bytes⟩ (format e).big := by
  let lane : Snapshot := ⟨full e xs.length 1,le,w.bytes⟩
  have size : lane.record.length = some xs.length := TypedImmutableGate.length ..
  have k := TypedSearch.key_proof (show 0 < 10 by decide)
  have hit := k.valid _ _ size (TypedArrayIndex.in_range.mp ⟨_,value⟩)
  refine ⟨hit,ready.protectedBytes,?_⟩
  let h : Heap Unit := ⟨[],()⟩
  let call : Calls Unit := fun _ _ _ h => (.typeError,h)
  have seen := (TypedArrayIndex.present (a:=lane) k.canonical hit h 0).2.2 call (.object lane.record.id)
  have actual := seen.symm.trans (ready.indexed 0 _ value Unit call h 0)
  exact (Objects.Completion.normal.inj (Prod.mk.inj (Option.some.inj actual)).1).trans (zero_value e)

theorem Start.inspect (init : Start locked a b) : readBack locked a b := by
  intro S h
  have k := TypedSearch.key_proof (show 0 < 10 by decide)
  have seen := TypedImmutableIndex.present (a:=a) init.lock init.valid
  rw [own_numeric _ _ _ k.canonical]
  rw [init.cell] at seen
  exact congrArg some seen

def Defined (locked : Protection) (a : Snapshot) (fields : Fields) (answer : Bool) :=
  ∀ (S : Type) (h : Heap S) (hook : TypedArrayWrite.Primitive S),
    define locked hook (fromView a) (fromHeap a h) (indexKey 0) fields =
      some (.normal answer,fromHeap a h)

theorem Start.answer (init : Start locked a b) (m : Mask) (d : Change) (s : Text) :
    Defined locked a (edited m d b s) (!d.touch) := by
  intro S h hook
  have k := TypedSearch.key_proof (show 0 < 10 by decide)
  have attempt := locked_definition (c:=fromView a) (s:=fromHeap a h)
    k.canonical init.valid init.lock hook (edited m d b s)
  rw [TypedArrayWrite.open_snapshot,init.cell,result] at attempt
  cases t : d.touch <;> rw [t] at attempt <;> exact attempt

inductive Event where
  | reflect (accepted : Bool)
  | describe
  | get
  | direct (fails : Bool)

def order (reflect bad : Bool) : List Event :=
  (if reflect then [Event.reflect (!bad),.describe,.get,.describe] else []) ++
    (if bad then [Event.describe] else []) ++ [.direct bad,.get,.describe]

def observed (locked : Protection) (a : Snapshot) (m : Mask) (d : Change)
    (b : Bool) (s : Text) : Event → Prop
  | .reflect answer => Defined locked a (edited m d b s) answer
  | .describe => ∃ t, Message (bag m d b s) t
  | .get => readBack locked a b
  | .direct bad => ∃ accepted, Defined locked a (edited m d b s) accepted ∧
      TypedArrayWrite.orThrow a.record.id (.normal accepted) =
        if bad then .typeError else .normal (.object a.record.id)

def Probe (locked : Protection) (a : Snapshot) (m : Mask) (d : Change)
    (b : Bool) (s : Text) (reflect bad : Bool) :=
  (∀ (S : Type) (hooks : Objects.Properties.Hooks S) (h : Heap S) (i : Nat),
    h.node i = some (bag m d b s) →
    Objects.Properties.toDescriptor hooks h 1 (.object i) = some (.normal (edited m d b s),h)) ∧
  ∀ ev ∈ order reflect bad, observed locked a m d b s ev

theorem probe (init : Start locked a b) (alt : Allowed (.primitive (.text s)))
    (m : Mask) (d : Change) (reflect : Bool) : Probe locked a m d b s reflect d.touch := by
  have answer := init.answer m d s
  have msg := message m d b alt
  have act : observed locked a m d b s (.direct d.touch) := by
    refine ⟨_,answer,?_⟩
    cases d.touch <;> rfl
  refine ⟨fun _ hooks _ _ => converted hooks m d b s,fun ev mem => ?_⟩
  have tail : ∀ x ∈ [Event.direct d.touch,.get,.describe], observed locked a m d b s x := by
    intro x h
    rcases List.mem_cons.mp h with eq|h
    · subst x; exact act
    rcases List.mem_cons.mp h with eq|h
    · subst x; exact init.inspect
    rw [List.mem_singleton] at h
    subst x; exact msg
  rcases List.mem_append.mp mem with rest|last
  · rcases List.mem_append.mp rest with first|extra
    · cases reflect
      · cases first
      rcases List.mem_cons.mp first with eq|first
      · subst ev;exact answer
      rcases List.mem_cons.mp first with eq|first
      · subst ev;exact msg
      rcases List.mem_cons.mp first with eq|first
      · subst ev;exact init.inspect
      rw [List.mem_singleton] at first
      subst ev;exact msg
    · split at extra
      · rw [List.mem_singleton] at extra
        subst ev; exact msg
      · cases extra
  · exact tail _ last
end JsProof.Test262.TypedImmutableDefine
