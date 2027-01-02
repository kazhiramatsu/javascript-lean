import FlowResizeSetSourceRead

/-! Execute the complete BigInt collection in one machine trace.
The final request must produce done. The budget counts elements,
so even an empty source performs that request. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (cell pack unpackCells)
open TypedRABSetSource (Row entries dst initial buffer combine offset toIndex)
open ByteConversions (Column)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {fixed le : Bool} {r : Region} {s : Buffer} {b u : Block}
  {h t : Bytes} {a w : Witness} {i : Nat} {x : Option Nat} {xs ys : Row} {vs : Column}
open Objects.Iteration
open IteratorResize (Level layout)
open Flow.Linear (isolate isolate_iff)
open GeneratorMeta (V)
variable {c : Level} {v : V} {z : Int}

def step (v : V) (i : Nat) (p : Column) : Code Level Column :=
  (isolate () (convert v)).bind fun result =>
    match result.1 with
    | .value z => (isolate (p,i) (append i (.big z))).bind fun writes => .done writes.2.1
    | _ => .blocked "failed BigInt conversion"

theorem step_ok (cast : Trace (convert v) () (.value z) ())
    (p : Column) (written : Trace (append i (.big z)) (p,i) () (p ++ [Values.Datum.big z],i+1)) :
    Runs machine (step v i p) c (p ++ [Values.Datum.big z]) c := by
  rw [step,Runs.bind_iff]
  exact ⟨(.value z,()),c,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp cast,rfl⟩,
    Runs.bind_iff.mpr ⟨((),p ++ [Values.Datum.big z],i+1),c,
      isolate_iff.mpr ⟨Flow.VM.execution_iff.mp written,rfl⟩,.done⟩⟩

def collect (r : Region) (e : Element) (le : Bool) (b : Block) :
    Nat → Column → Nat → Code Level Column
  | _,p,0 => (advance r e le b).bind fun result =>
      match result with
      | none => .done p
      | some _ => .blocked "unconsumed element"
  | i,p,n+1 => (advance r e le b).bind fun result =>
      match result with
      | none => .blocked "premature exhaustion"
      | some v => (step v i p).bind fun q => collect r e le b (i+1) q n

theorem collected (loop : Loop r e le b c i vs) (p : Column) :
    ∃ last, Trace (collect r e le b i p vs.length) c (p ++ vs) last ∧
      last.cursor.source = none := by
  induction loop generalizing p with
  | @stop c i done =>
    let u := Indexed.stopped c
    let a := Indexed.finish layout u
    have got : Runs machine (advance r e le b) c none a.2 :=
      advance_run (out:=a) done (Indexed.emitted layout u .undef true).2
    refine ⟨a.2,?_,rfl⟩
    rw [List.append_nil,Trace,Flow.VM.execution_iff,List.length_nil,collect,Runs.bind_iff]
    exact ⟨_,_,got,.done⟩
  | @item c v z i tail got cast writes _ ih =>
    let u := Indexed.advance c c.cursor.index
    let a := Indexed.emit layout u v false
    have read : Runs machine (advance r e le b) c (some v) a.2 :=
      advance_run (out:=a) got (Indexed.emitted layout u v false).2
    obtain ⟨last,ran,closed⟩ := ih (p ++ [Values.Datum.big z])
    rw [List.append_assoc,List.singleton_append] at ran
    refine ⟨last,?_,closed⟩
    rw [Trace,Flow.VM.execution_iff,List.length_cons,collect,Runs.bind_iff]
    exact ⟨_,_,read,Runs.bind_iff.mpr ⟨_,_,step_ok cast p (writes p),Flow.VM.execution_iff.mp ran⟩⟩

end JsProof.Test262.ResizeSetSource
