import FlowTypedSetResizeProxy

/-! A successful resize is required exactly when the selected Get
triggers one. Preserve the count, heap result and capacity witness. -/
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
open Flow.Linear (isolate isolate_eq)
open Objects.Resizable (resize)
variable {atCall : Option Nat}

def allowed (p : Call) (e : Element) (atCall : Option Nat) (b : Block) :=
  let size := p.after*e.bytes
  if p.trigger = atCall then
    decide ((Objects.DataViews.toIndex (.ofNat size)).toOption = some size) &&
      (resize 0 b size true).1
  else true

theorem allowed_iff : allowed p e atCall b = true ↔
    Changed p e atCall b (maybeResize p e atCall b) := by
  unfold allowed Changed maybeResize
  dsimp only
  by_cases hit : p.trigger = atCall
  · rw [ite_eq_left hit,ite_eq_left hit,ite_eq_left hit,
      Bool.and_eq_true,decide_eq_true_eq,← Objects.Resizable.resize_iff]
    apply and_congr
    · cases Objects.DataViews.toIndex (.ofNat (p.after*e.bytes)) with
      | error => exact ⟨fun no => (nomatch no),fun no => nomatch no⟩
      | ok y => exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩
    · cases resize 0 b (p.after*e.bytes) true with
      | mk ok data => exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩
  · rw [ite_eq_right hit,ite_eq_right hit,ite_eq_right hit]
    exact ⟨fun _ => rfl,fun _ => rfl⟩

def get (p : Call) (e : Element) (k : Key) : Code State V := .read fun s =>
  (isolate (heap s.block s.requested) (read p e k)).bind fun out =>
    match out.1 with
    | .normal v =>
      let atCall := if k = lengthKey then none else some (s.requested+1)
      require (allowed p e atCall s.block = true) (.write out.2.extra (.done v))
    | _ => .blocked "unexpected trap error"

theorem get_iff : Trace (get p e k) ⟨b,n⟩ v ⟨t,m⟩ ↔
    readProxy p e b n k = some (.normal v,heap t m) ∧
    Changed p e (if k = lengthKey then none else some (n+1)) b t := by
  rw [Trace,Flow.Linear.trace_iff,get,effect,sequence,isolate_eq]
  dsimp only
  rw [read_effect,checked,trap]
  by_cases len : k = lengthKey
  · rw [ite_eq_left len,ite_eq_left len]
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    by_cases permit : allowed p e none b = true
    · rw [Flow.Linear.require,ite_eq_left permit,effect,effect]
      constructor
      · rintro eq; cases eq; exact ⟨rfl,allowed_iff.mp permit⟩
      · rintro ⟨eq,_⟩; cases eq; rfl
    · rw [Flow.Linear.require,ite_eq_right permit,effect]
      constructor
      · intro no; cases no
      · rintro ⟨eq,ok⟩; cases eq; exact False.elim (permit (allowed_iff.mpr ok))
  · rw [ite_eq_right len,ite_eq_right len]
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    by_cases permit : allowed p e (some (n+1)) b = true
    · rw [Flow.Linear.require,ite_eq_left permit,effect,effect]
      constructor
      · rintro eq; cases eq; exact ⟨rfl,allowed_iff.mp permit⟩
      · rintro ⟨eq,_⟩; cases eq; rfl
    · rw [Flow.Linear.require,ite_eq_right permit,effect]
      constructor
      · intro no; cases no
      · rintro ⟨eq,ok⟩; cases eq; exact False.elim (permit (allowed_iff.mpr ok))

end JsProof.Test262.TypedSetResizeComposition
