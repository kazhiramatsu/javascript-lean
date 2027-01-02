import Test262IteratorResize
import FlowTypedResizeBlock
import FlowLinearFetch

/-! Execute the logical cursor first. Each yield pushes a normalized
row before testing the resize trigger. Running out of observations
without a terminating request is an unavailable execution. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeIteration
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
variable {e : Element} {le : Bool} {p : IteratorResize.Plan}
  {s t : IteratorResize.State} {b c : Block} {w u : Level} {out : Answer}
  {x : Row} {z : Final} {exit : IteratorResize.Exit} {fuel : Nat}

def updateState (p : IteratorResize.Plan) : Code IteratorResize.State Unit :=
  .read fun s => match s.due p with
    | none => .done ()
    | some n => require (n ≤ 8) (.write (s.applyResize n) (.done ()))

theorem update_iff :
    Runs machine (updateState p) s () t ↔ update s p = some t := by
  rw [updateState,Runs.read_iff,update]
  cases s.due p with
  | none =>
    rw [Runs.done_iff,Option.some.injEq]
    exact ⟨And.right,fun eq => ⟨rfl,eq⟩⟩
  | some n =>
    rw [require_iff,Runs.write_iff,Runs.done_iff]
    dsimp only
    by_cases fit : n ≤ 8
    · rw [ite_eq_left fit,Option.some.injEq]
      exact ⟨fun h => h.2.2,fun eq => ⟨fit,rfl,eq⟩⟩
    · rw [ite_eq_right fit]
      exact ⟨fun h => False.elim (fit h.1),fun h => nomatch h⟩

def next (p : IteratorResize.Plan) : Code IteratorResize.State Pull :=
  .read fun s => .done (pull s.memory p.region s.index p.kind)

def logical (p : IteratorResize.Plan) : Nat → Code IteratorResize.State IteratorResize.Exit
  | 0 => .blocked "cursor still live"
  | n+1 => (next p).bind fun
    | .typeError => .done .typeError
    | .done => .done .complete
    | .yield row => .read fun s => .write (s.push row) <|
        (updateState p).bind fun _ => logical p n

theorem logical_iff : DataViewFlow.Trace (logical p fuel) s exit t ↔
    collect p fuel s = some (exit,t) := by
  rw [DataViewFlow.Trace,Flow.VM.execution_iff]
  induction fuel generalizing s with
  | zero => exact ⟨(fun run => by cases run),(fun h => nomatch h)⟩
  | succ n ih =>
    rw [logical,Runs.bind_iff,collect]
    have one {A : Type} {k : Pull → Code IteratorResize.State A} {a : A} :
        (∃ v mid, Runs machine (next p) s v mid ∧ Runs machine (k v) mid a t) ↔
          Runs machine (k (pull s.memory p.region s.index p.kind)) s a t := by
      constructor
      · rintro ⟨v,mid,run,tail⟩
        cases Runs.read_iff.mp run
        exact tail
      · exact fun run => ⟨_,_,.read .done,run⟩
    rw [one]
    cases pull s.memory p.region s.index p.kind with
    | typeError | done => rw [Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
    | yield row =>
      rw [Runs.read_iff,Runs.write_iff,Runs.bind_iff]
      constructor
      · rintro ⟨⟨⟩,mid,change,tail⟩
        dsimp only
        rw [update_iff.mp change]
        exact ih.mp tail
      · intro ok
        obtain ⟨mid,changed,rest⟩ := GeneratorMeta.unpack ok
        exact ⟨(),mid,update_iff.mpr changed,ih.mpr rest⟩

end JsProof.Test262.ResizeIteration
