import FlowTypedSequenceCall
import FlowTypedTransferDrive
import Test262TypedFromEdit

/-! Edits and integer-indexed stores share a destination image. The
write bounds come from the image supplied at the instant of the store.
An invalid index leaves the current image unchanged. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromEditComposition
open TypedFromEdit
open TypedStaticEdit (Image)
open Objects.TypedArrays.Static (Phase End)
open Flow.Linear (Code machine expansion effect sequence fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedStaticGate.Id (ctor src typed fromFn)
variable {h t : Memory} {p : TypedFromEdit.Program} {q : Config} {le : Bool}
open Objects.Resizable (resized)
open TypedArrayWrite (Layout encode)
variable {W A : Type} {a b : Image} {i : Nat} {c : Layout} {d : Values.Datum}

def edit (a : Image) (next : Option Nat) (k : Image → Code W A) : Code W A :=
  match a.capacity with
  | .detached => .blocked "detached image"
  | .live length => match next with
    | none => k {a with capacity:=.detached}
    | some n => require (n ≤ a.maximum) <|
        let t := resized 0 ⟨length,a.maximum,a.data⟩ n
        k ⟨.live t.size,t.maximum,t.data⟩

theorem edit_effect (a : Image) (next : Option Nat) (k : Image → Code W A) (s : W) :
    effect (edit a next k) s = (a.edit next >>= fun t => effect (k t) s) := by
  rw [edit]
  cases cap : a.capacity with
  | detached => cases next <;> rw [Image.edit,cap] <;> rfl
  | live len =>
    cases next with
    | none => rw [Image.edit,cap]; rfl
    | some n =>
      rw [Image.edit,cap]
      dsimp only
      by_cases good : n ≤ a.maximum
      · rw [require,ite_eq_left good,decide_eq_true good]; rfl
      · rw [require,ite_eq_right good,decide_eq_false good]; rfl

def paint (a : Image) (c : Layout) (i : Nat) (d : Values.Datum)
    (k : Image → Code W A) : Code W A :=
  require (i < 10) <|
    if i < a.count c then
      fetch (encode c d) fun result =>
        k {a with data := ((a.snap c).span i).write result.1 a.data}
    else k a

theorem paint_effect (a : Image) (c : Layout) (i : Nat) (d : Values.Datum)
    (k : Image → Code W A) (s : W) :
    effect (paint a c i d k) s = (a.paint c i d >>= fun t => effect (k t) s) := by
  rw [paint,Image.paint,require]
  by_cases size : i < 10
  · rw [ite_eq_left size,decide_eq_true size]
    by_cases live : i < a.count c
    · rw [ite_eq_left live,ite_eq_left live]
      cases encode c d with
      | none => rfl
      | some x => cases x; rfl
    · rw [ite_eq_right live,ite_eq_right live]; rfl
  · rw [ite_eq_right size,decide_eq_false size]; rfl

theorem mutation (run : Trace (paint a c i d .done) () b ()) :
    TypedStaticEdit.Painted a c i d b := by
  rw [Trace,Flow.Linear.trace_iff,paint_effect] at run
  cases eq : a.paint c i d with
  | none => rw [eq] at run; cases run
  | some t => rw [eq] at run; cases run; exact TypedStaticEdit.painted eq

theorem outside (cut : a.count c ≤ i) (small : i < 10) :
    Trace (paint a c i d .done) () a () := by
  rw [Trace,Flow.Linear.trace_iff,paint_effect,TypedStaticEdit.outside cut small]
  rfl

end JsProof.Test262.TypedFromEditComposition
