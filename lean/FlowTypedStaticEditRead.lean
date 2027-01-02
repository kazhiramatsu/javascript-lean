import FlowTypedStaticEditConvert
import FlowTypedStorageRead
import Test262TypedStaticEditInspect

/-! Read successive integer-indexed properties. Each receipt includes
the heap immediately after the read, so agreement at the end cannot
conceal a side effect in the middle. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticEditComposition
open TypedStaticEdit (Image Methods symbol)
open TypedFromEdit (Memory State saved)
open TypedFromEditComposition (paint paint_effect)
open TypedArrayWrite (Layout)
open Objects (Calls Heap)
open Objects.TypedArrays.Species (number)
open Flow.Linear (Code machine effect sequence continue_eq effect_of_implements fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open TypedSequencePlans (Handler)
variable {h t : Memory} {a : Image} {c : Layout} {i : Nat} {xs : List Nat}
  {ops : Methods} {m : Flow.Coercion.Methods State Empty Empty}
open Objects.Assign (indexKey)
open Objects (Outcome)
variable {S : Type} {g : Heap S} {fn : Calls S} {fuel x : Nat}

def read (a : Image) (c : Layout) (fn : Calls S) (fuel : Nat) :
    Nat → Nat → Code (Heap S) (List (Outcome S V))
  | _,0 => .done []
  | i,n+1 => (TypedStorage.read fn (a.snap c) (indexKey i) (.object c.id) fuel).bind fun result =>
      .read fun u => (read a c fn fuel (i+1) n).bind fun tail => .done ((result,u)::tail)

def CheckedRows (a : Image) (c : Layout) (fn : Calls S) (fuel : Nat) (h : Heap S)
    (i : Nat) (xs : List Nat) :=
  Trace (read a c fn fuel i xs.length) h (xs.map fun n => (.normal (number n),h)) h

theorem cons_iff : CheckedRows a c fn fuel g i (x::xs) ↔
    TypedArrayIndex.fetch fn (a.snap c) g (indexKey i) (.object c.id) fuel =
      some (.normal (number x),g) ∧ CheckedRows a c fn fuel g (i+1) xs := by
  rw [CheckedRows,CheckedRows,List.length_cons,List.map_cons,read,Trace,Trace,
    Flow.Linear.trace_iff,Flow.Linear.trace_iff,sequence,TypedStorage.read_effect]
  cases TypedArrayIndex.fetch fn (a.snap c) g (indexKey i) (.object c.id) fuel with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some pair =>
    obtain ⟨v,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [effect,sequence]
    rw [Option.some.injEq,Prod.mk.injEq]
    constructor
    · cases tail : effect (read a c fn fuel (i+1) xs.length) t with
      | none => intro h; cases h
      | some pair =>
        obtain ⟨rest,u⟩ := pair
        dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
        rw [Option.some.injEq,Prod.mk.injEq,List.cons.injEq,Prod.mk.injEq]
        rintro ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
        exact ⟨⟨rfl,rfl⟩,tail⟩
    · rintro ⟨⟨rfl,rfl⟩,tail⟩; rw [tail]; rfl

def Rows (a : Image) (c : Layout) (i : Nat) (xs : List Nat) :=
  ∀ (S : Type) (h : Heap S) fn fuel, CheckedRows a c fn fuel h i xs

theorem rows_iff : Rows a c i xs ↔ TypedStaticEdit.Seen a c i xs := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => .nil,fun _ _ _ _ _ => .refl⟩
  | cons x xs ih =>
    constructor
    · intro checked
      exact .step (fun S g fn f => (cons_iff.mp (checked S g fn f)).1)
        (ih.mp (fun S g fn f => (cons_iff.mp (checked S g fn f)).2))
    · intro seen
      cases seen with
      | step hd tl => exact fun S g fn f => cons_iff.mpr ⟨hd S g fn f,ih.mpr tl S g fn f⟩

end JsProof.Test262.TypedStaticEditComposition
