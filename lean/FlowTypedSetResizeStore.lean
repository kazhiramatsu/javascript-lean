import FlowTypedTransferDirect
import FlowTypedCallbackWriteIndexed
import Test262TypedSetResizeRules

/-! Primitive indexed writes on a resizable block. The block contains
no caller heap. The correspondence quantifies over every auxiliary
heap and callback, retaining the length and maximum capacity. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResizeComposition
open TypedSetResize
open Objects (Heap Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (Operation Frame Action Phase Status)
open IteratorResize (Region owner)
open Flow.Linear (Code effect machine expansion sequence require fetch store)
open DataViewFlow (Trace)
open Values (Datum Number)
open GeneratorMeta (V)
variable {r : Region} {e : Element} {le : Bool} {b t u : Block} {k : Key}
  {i n m j : Nat} {x : Datum} {v : V} {p : Call} {q f : Frame} {act : Action}
  {phase : Phase} {result : Status}
open TypedArrayWrite (position encode scalar)
variable {S : Type} {h : Heap S} {d : Datum} {y : Number}

theorem same_block {a : Block} (max : a.maximum = b.maximum) (h : Heap S) :
    a = t ↔ t.maximum = b.maximum ∧ memory a h = memory t h := by
  constructor
  · rintro rfl; exact ⟨max,rfl⟩
  · rintro ⟨limit,eq⟩
    have size : Objects.TypedArrays.Capacity.live a.size = .live t.size :=
      congrArg TypedArrayWrite.State.capacity eq
    have data : a.data = t.data := congrArg TypedArrayWrite.State.bytes eq
    have bound := max.trans limit.symm
    cases a; cases t
    cases size; cases data; cases bound
    rfl

def changeData (r : Region) (e : Element) (le : Bool) (y : Number) (d : Datum) :
    Code Block Unit := .read fun b =>
  match position (r.record e b) y with
  | none => .done ()
  | some i => fetch (encode (layout r e le) d) fun encoded =>
    .write {b with data := ((snap r e le b).span i).write encoded.1 b.data} (.done ())

theorem update_iff (h : Heap S) :
    store (changeData r e le y d) b = some t ↔ t.maximum = b.maximum ∧
      TypedArrayWrite.commit (layout r e le) (memory b h) y d = some (memory t h) := by
  rw [changeData,Flow.Linear.store_read,TypedArrayWrite.commit]
  change _ ↔ _ ∧ (match position (r.record e b) y with
    | none => some (memory b h)
    | some i => do
      let (word,_) ← encode (layout r e le) d
      return TypedArrayWrite.write (layout r e le) (memory b h) i word) = _
  cases position (r.record e b) y with
  | none =>
    change some b = some t ↔ _ ∧ some (memory b h) = some (memory t h)
    rw [Option.some.injEq,Option.some.injEq]
    exact same_block rfl h
  | some i =>
    cases encode (layout r e le) d with
    | none => exact ⟨fun no => (nomatch no),fun no => nomatch no.2⟩
    | some word =>
      rcases word with ⟨a,_⟩
      let u := {b with data := ((snap r e le b).span i).write a b.data}
      change some u = some t ↔ _ ∧ some (memory u h) = some (memory t h)
      rw [Option.some.injEq,Option.some.injEq]
      exact same_block rfl h

def asNumber (r : Region) (e : Element) (le : Bool) (y : Number) (x : Datum) :
    Code Block Unit :=
  fetch (scalar (TypedArrayWrite.isBig e) x) fun
    | .normal d => changeData r e le y d
    | _ => .blocked "element conversion failed"

theorem cast_iff (hook : TypedArrayWrite.Primitive S) (h : Heap S) :
    store (asNumber r e le y x) b = some t ↔ t.maximum = b.maximum ∧
    TypedArrayWrite.put hook (layout r e le) (memory b h) y (.primitive x) =
      some (.normal true,memory t h) := by
  rw [asNumber,TypedArrayWrite.put,TypedArrayWrite.convert,TypedArrayWrite.raw]
  dsimp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rw [show (layout r e le).view.element = e from rfl]
  cases scalar (TypedArrayWrite.isBig e) x with
  | none => exact ⟨fun no => (nomatch no),fun no => nomatch no.2⟩
  | some status =>
    cases status with
    | normal d =>
      rw [Flow.Linear.store_fetch]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [update_iff h]
      cases TypedArrayWrite.commit (layout r e le) (memory b h) y d with
      | none => exact ⟨fun no => (nomatch no.2),fun no => nomatch no.2⟩
      | some u =>
        constructor
        · rintro ⟨m,eq⟩; cases eq; exact ⟨m,rfl⟩
        · rintro ⟨m,eq⟩; cases eq; exact ⟨m,rfl⟩
    | _ => exact ⟨fun no => (nomatch no),fun no => nomatch no.2⟩

def put (r : Region) (e : Element) (le : Bool) (i : Nat) (x : Datum) : Code Block Unit :=
  fetch (TypedArrayUpdate.numeric (indexKey i)) fun y => asNumber r e le y x

theorem put_iff (hook : TypedArrayWrite.Primitive S) (call : Objects.Calls S) (h : Heap S) :
    Trace (put r e le i x) b () t ↔ t.maximum = b.maximum ∧
    TypedArrayWrite.setIndexed hook call (layout r e le) (memory b h)
      (indexKey i) (.primitive x) (.object owner) = some (.normal true,memory t h) := by
  rw [Trace,Flow.Linear.store_trace,put,TypedArrayUpdate.numeric,TypedArrayWrite.setIndexed]
  cases TypedArrayIndex.route (indexKey i) with
  | none => exact ⟨fun no => (nomatch no),fun no => nomatch no.2⟩
  | some route =>
    cases route with
    | ordinary => exact ⟨fun no => (nomatch no),fun no => nomatch no.2⟩
    | numeric y =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,fetch]
      rw [TypedArrayWrite.setAt,show (layout r e le).id = owner from rfl,ite_eq_left rfl,cast_iff hook h]

theorem put_size (run : Trace (put r e le i x) b () t) : t.size = b.size := by
  rw [Trace,Flow.Linear.store_trace,put,Flow.Linear.store_fetch] at run
  generalize TypedArrayUpdate.numeric (indexKey i) = result at run
  cases result with
  | none => cases run
  | some y =>
    dsimp only [Option.bind_eq_bind,Option.bind_some] at run
    rw [asNumber,Flow.Linear.store_fetch] at run
    generalize scalar (TypedArrayWrite.isBig e) x = result at run
    cases result with
    | none => cases run
    | some status =>
      cases status with
      | normal d =>
        dsimp only [Option.bind_eq_bind,Option.bind_some] at run
        rw [changeData,Flow.Linear.store_read] at run
        generalize position (r.record e b) y = result at run
        cases result with
        | none => cases run; rfl
        | some j =>
          generalize encode (layout r e le) d = result at run
          cases result with
          | none => cases run
          | some pair => cases run; rfl
      | _ => cases run

theorem stored_iff : Trace (put r e le i x) b () t ↔ Stored r e le i x b t := by
  let hook : TypedArrayWrite.Primitive Unit := fun _ _ => none
  let call : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)
  let h : Heap Unit := ⟨[],()⟩
  exact ⟨fun run => ⟨put_size run,((put_iff hook call h).mp run).1,fun hook call h =>
    ((put_iff hook call h).mp run).2⟩,fun ok => (put_iff hook call h).mpr ⟨ok.2.1,ok.2.2 hook call h⟩⟩

theorem embedded (hook : TypedArrayWrite.Primitive S) (h : Heap S) :
    Trace (put r e le i x) b () t ↔ t.maximum = b.maximum ∧
    Trace (TypedWriteComposition.indexed hook (layout r e le) (indexKey i) (.primitive x))
      (memory b h) (.normal true) (memory t h) := by
  rw [show Trace (TypedWriteComposition.indexed hook (layout r e le) (indexKey i)
    (.primitive x)) (memory b h) (.normal true) (memory t h) ↔ _ from
      TypedWriteComposition.indexed_iff]
  constructor
  · intro run
    have ok := stored_iff.mp run
    exact ⟨ok.2.1,fun call => ok.2.2 hook call h⟩
  · rintro ⟨limit,ran⟩
    let call : Objects.Calls S := fun _ _ _ state => (.typeError,state)
    exact (put_iff hook call h).mpr ⟨limit,ran call⟩

end JsProof.Test262.TypedSetResizeComposition
