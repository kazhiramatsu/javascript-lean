import FlowLinearFetch
import FlowResizeBorrowedSliceRun

/-! Read the returned array through ordinary getters. A missing
property reads as undefined, not as an own undefined descriptor.
The chosen getter table can only throw, so a successful read leaves
the heap unchanged. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BorrowedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image owner extent span)
open GeneratorMeta (V num)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Assign (lengthKey indexKey)
open TypedArrayResize (format)
open Flow.Linear (effect fetch require isolate)
open Values (Datum)
variable {a : Slice} {big le : Bool} {e : Element} {s : Buffer} {h t : Memory}
  {b after : Block} {i j k n : Nat} {args : List V}
open IteratorSearch (inert)
open IteratorResizeSlice (Reads Slots)
open IteratorResizeCallback (normalize)
open Flow.Linear (require_iff fetch_runs)
variable {v : V} {key : Objects.Key} {xs : List Datum}

def get (id : Nat) (key : Objects.Key) : Code Memory V :=
  .read fun h =>
  (TypedIntrinsic.read inert id key h.nodes.length).bind fun status =>
    match status with
    | .normal x => .done x
    | _ => .blocked "result property lookup failed"

theorem unchanged (known : Objects.Get inert h i key (.object i)
    h.nodes.length (.normal v,t)) : t = h := by
  obtain ⟨hit,_,read⟩ := known
  generalize hit.map Objects.Found.descriptor = descriptor at read
  cases read <;> rfl

theorem get_iff : Runs machine (get i key) h v t ↔ Reads h i key v ∧ t = h := by
  rw [get,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨status,u,ran,done⟩
    cases status with
    | normal x =>
      cases done
      have known := TypedIntrinsic.read_iff.mp ran
      have same := unchanged known
      subst t
      exact ⟨known,rfl⟩
    | _ => cases done
  · rintro ⟨read,rfl⟩
    exact ⟨.normal v,_,TypedIntrinsic.read_iff.mpr read,.done⟩

def slots (id : Nat) : Nat → List Datum → Code Memory Unit
  | _,[] => .done ()
  | k,x::xs =>
    (get id (indexKey k)).bind fun v =>
      fetch (normalize v) fun d => require (d = x) (slots id (k+1) xs)

theorem slots_iff : Runs machine (slots i k xs) h () t ↔ Slots h i k xs ∧ t = h := by
  induction xs generalizing k with
  | nil =>
    constructor
    · intro done;cases done;exact ⟨.done,rfl⟩
    · rintro ⟨_,rfl⟩;exact .done
  | cons x xs ih =>
    rw [slots,Runs.bind_iff]
    constructor
    · rintro ⟨v,u,read,tail⟩
      obtain ⟨hit,rfl⟩ := get_iff.mp read
      obtain ⟨d,conv,ok⟩ := fetch_runs.mp tail
      obtain ⟨rfl,more⟩ := require_iff.mp ok
      exact ⟨.next hit conv (ih.mp more).1,(ih.mp more).2⟩
    · rintro ⟨ok,eq⟩
      cases ok with
      | next hit conv more =>
        exact ⟨_,_,get_iff.mpr ⟨hit,rfl⟩,fetch_runs.mpr
          ⟨_,conv,require_iff.mpr ⟨rfl,ih.mpr ⟨more,eq⟩⟩⟩⟩

def compare (id : Nat) (xs : List Datum) : Code Memory Unit :=
  (get id lengthKey).bind fun len => require (len = num xs.length) (slots id 0 xs)

theorem compare_iff :
    Runs machine (compare i xs) h () t ↔ IteratorResizeSlice.Equal h i xs ∧ t = h := by
  rw [compare,Runs.bind_iff]
  constructor
  · rintro ⟨len,u,read,rest⟩
    obtain ⟨hit,rfl⟩ := get_iff.mp read
    obtain ⟨rfl,items⟩ := require_iff.mp rest
    exact ⟨⟨hit,(slots_iff.mp items).1⟩,(slots_iff.mp items).2⟩
  · rintro ⟨⟨len,items⟩,eq⟩
    exact ⟨_,_,get_iff.mpr ⟨len,rfl⟩,require_iff.mpr ⟨rfl,slots_iff.mpr ⟨items,eq⟩⟩⟩

end JsProof.Test262.BorrowedSlice
