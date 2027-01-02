import FlowTypedRABResultOutput

/-! Scan and verify one result. The concrete byte read attached to
each logged invocation follows from this exact run and the image
established at the preceding mutation boundary. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeResults
open TypedRABResult (Operation Query callback inputs result plan Reads StoredResult Order Equality)
open TypedRABCallback (Memory initial sink)
open IteratorRegrow (Views)
open IteratorResize (Buffer Region Image)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow.Callback
open Flow (Runs)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open ByteConversions (Column atIndex)
open DataViewFlow (Trace)
variable {q : Query} {op : Operation} {vs : Views} {e : Element} {le big derived : Bool}
  {b : Block} {r : Region} {s : Buffer} {i n : Nat} {xs ys : Column}
  {t : Trail TypedRABCallback.State}
open TypedArrayFactoryComposition (required followed)
open IteratorResizeCallback (projected)
open TypedRABResult (cell)
open Objects.TypedArrays.Callback (visited)

def checked (op : Operation) (big : Bool) (n : Nat) (xs : Column)
    (t : Trail TypedRABCallback.State) : Code Unit Unit :=
  require (t.events.length = n) <| require (t.result = .normal (.object sink)) <|
    require ((result t).all (cell big) = true) (verify n xs t op)

def visit (op : Operation) (r : Region) (s : Buffer) (big : Bool) (n : Nat) (xs : Column) :
    Code Unit (Trail TypedRABCallback.State) :=
  (scan op r s big n).bind fun t =>
    (checked op big n xs t).bind fun _ => .done t

theorem visit_iff : Trace (visit op r s big n xs) () t () ↔
    Trace (scan op r s big n) () t () ∧ Trace (checked op big n xs t) () () () := by
  rw [visit,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨u,⟨⟩,exec,run⟩
    obtain ⟨⟨⟩,_,post,done⟩ := Runs.bind_iff.mp run
    cases done
    exact ⟨Flow.VM.execution_iff.mpr exec,Flow.VM.execution_iff.mpr post⟩
  · rintro ⟨exec,ok⟩
    exact ⟨t,(),Flow.VM.execution_iff.mp exec,
      Runs.bind_iff.mpr ⟨(),(),Flow.VM.execution_iff.mp ok,.done⟩⟩

theorem reads_iff (image : Image e le s b) (live : r.length s.size = some n) :
    Trace (visit op r s (format e).big n xs) () t () ↔ Reads op r s e le b n xs t := by
  rw [visit_iff,scan_iff,checked,required,required,required,verify_iff]
  constructor
  · rintro ⟨ran,count,target,scalars,check⟩
    have captured := (IteratorResize.measured image).trans live
    refine ⟨captured,TypedSpeciesDefault.valid_result captured,ran,?_,count,target,scalars,check⟩
    intro event mem
    let p := plan op r s (format e).big n
    obtain ⟨_,pos,progress,v,inside,read,eq⟩ := visited ran mem
    exact ⟨p.index pos,progress,v,Objects.TypedArrays.Callback.in_bounds (q:=p) inside,
      (projected image r _).trans read,eq⟩
  · intro ok
    exact ⟨ok.visits,ok.count,ok.target,ok.scalars,ok.checks⟩

theorem read_back (image : Image e le s b) (live : r.length s.size = some n)
    (run : Trace (visit op r s (format e).big n xs) () t ())
    {ev : Objects.ArrayCallback.Event} (member : ev ∈ t.events) :
    ∃ i step v, i < n ∧ Trace (ResizeAccess.read r e le i) b v b ∧
      ev = (plan op r s (format e).big n).event step i v := by
  obtain ⟨i,step,v,lt,seen,eq⟩ := ((reads_iff image live).mp run).positions ev member
  exact ⟨i,step,v,lt,ResizeAccess.read_iff.mpr ⟨seen,rfl⟩,eq⟩

end JsProof.Test262.ResizeResults
