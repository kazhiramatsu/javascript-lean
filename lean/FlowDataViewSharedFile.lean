import FlowDataViewSharedScript

/-!
Every reported read has at least one coherent source per byte, and
all such choices produce the checked value for every admitted encoding.
This theorem uses the single-agent grammar of DataViewShared.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewSharedComposition
open Objects Objects.DataViews Flow.Linear DataViewShared
open DataViewFlow (Trace)
open DataViewBytes (Event World advance InBounds V)
open DataViewBytesComposition (At statement)
variable {h t u : World} {es pre post : List Event} {strict : Bool}
  {xs ys p : DataViewShared.Program} {a : Access} {w : Update} {v : V}
  {before after : World} {pick : Encoding} {bytes : Bytes}


structure File (p : DataViewShared.Program) (es : List Event) (last : World) : Prop where
  isolated : eligible p = true
  execution : Trace (program p) {} es last
  canonical : Admits Update.word last.writes

theorem file_iff : File p es t ↔ Verified p es t := by
  constructor
  · intro ok
    exact ⟨ok.isolated,script_iff.mp ok.execution⟩
  · intro ok
    exact ⟨ok.isolated,script_iff.mpr ok.run,ok.admissible⟩

theorem coherent (ok : File p (pre ++ .read a v :: post) t) :
    ∃ before after, At (project p) {} pre before (.read a v) after post t ∧
      (∃ bytes, Isolated.Coherent Update.word before.writes a.span bytes ∧
        a.op.format.decode (a.span.read bytes) = v) ∧
      ∀ pick bytes, Admits pick t.writes → Isolated.Coherent pick before.writes a.span bytes →
        a.op.format.decode (a.span.read bytes) = v := by
  obtain ⟨b,k,loc,_,_,all⟩ := sources ok.execution
  obtain ⟨⟨values,yes⟩,every⟩ := all _ ok.canonical
  exact ⟨b,k,loc,⟨values,yes,(every _ yes).2.2⟩,
    fun _ _ a b => ((all _ a).2 _ b).2.2⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ a b ts body events last, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ File body events last

theorem pass_iff {effective : String} :
    Pass strict effective ↔ DataViewShared.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl file_iff)

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : DataViewShared.Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,done⟩ := verified_iff.mp ok
  exact ⟨_,_,_,_,_,_,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr done⟩

end JsProof.Test262.DataViewSharedComposition
