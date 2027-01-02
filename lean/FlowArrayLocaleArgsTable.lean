import FlowArrayLocaleArgsSpy
import FlowTypedSequenceCollect
import FlowLinearFetch

/-! Spread each row's arguments from its actual heap node. Nested and
outer iterators must reach done with the original array still present. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleArgsComposition
open ArrayLocaleElements.Args
open GeneratorMeta (V str ascii key)
open Values (Text)
open Objects (Object Heap)
open Flow.Linear (Code machine effect require require_eq)
open Flow.Effect (Implements)
open DataViewFlow (Trace)
variable {p : ArrayLocaleElements.Args.Program} {v : V} {args : List V} {t : Memory}
  {reply : Text} {r : Row} {kind : ArrayLocaleElements.Args.Kind} {intl : Bool} {k : Nat}
  {h : Heap Unit} {rows : List Row}
open Flow.TypedSequence (drain drain_iff)
open Flow.Linear (fetch fetch_done)
open Objects.Iteration
variable {xs : List V}

def Spread (h : Heap Unit) (k : Nat) (xs : List V) :=
  ∃ z, Trace (drain (Indexed.plain ⟨0,1⟩) (xs.length+1)) (Indexed.start h k .value) xs z ∧
    Trace (fetch (z.heap.node k) .done) () (Objects.ArrayJoin.Dense.array id xs) () ∧
    z.cursor.source = none

theorem spread_iff : Spread h k xs ↔ Collected h k xs := by
  apply exists_congr
  intro z
  rw [Trace,drain_iff,Trace,Flow.VM.execution_iff,fetch_done]
  exact ⟨fun ⟨⟨all,_⟩,⟨node,_⟩,done⟩ => ⟨all,node,done⟩,fun ⟨all,node,done⟩ =>
    ⟨⟨all,Nat.lt_succ_self _⟩,⟨node,rfl⟩,done⟩⟩

def read (k : Objects.Key) : Code Object (Option Objects.Descriptor) :=
  .read fun o => .done (o.own k)

theorem read_iff {o : Object} {key : Objects.Key} {d : Option Objects.Descriptor} :
    Trace (read key) o d o ↔ o.own key = d := by
  rw [read,Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,Flow.Runs.done_iff]
  exact ⟨And.left,fun eq => ⟨eq,rfl⟩⟩

def RowChecks (h : Heap Unit) (k : Nat) (r : Row) :=
  let o := object k r
  Trace (fetch (h.node k) .done) () o () ∧
    Trace (read (key "label")) o (some (.fresh (.primitive (.text r.label)))) o ∧
    Trace (read (key "args")) o (some (.fresh (.object (k+1)))) o ∧
    Trace (read (key "expectedArgs")) o none o ∧
    Trace (fetch (h.node (k+1)) .done) () (Objects.ArrayJoin.Dense.array id r.actual) () ∧
    Spread h (k+1) r.actual

theorem row_iff : RowChecks h k r ↔ Entry h k r := by
  unfold RowChecks
  dsimp only
  rw [read_iff,read_iff,read_iff,spread_iff,Trace,Flow.VM.execution_iff,fetch_done,
    Trace,Flow.VM.execution_iff,fetch_done]
  exact ⟨fun ⟨⟨entry,_⟩,label,args,extra,⟨arr,_⟩,calls⟩ =>
    ⟨entry,label,args,extra,arr,calls⟩,fun ok =>
    ⟨⟨ok.record,rfl⟩,ok.label,ok.args,ok.extra,⟨ok.array,rfl⟩,ok.spread⟩⟩

end JsProof.Test262.ArrayLocaleArgsComposition
