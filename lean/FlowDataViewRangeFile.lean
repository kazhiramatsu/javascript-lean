import FlowDataViewRangeScript

/-!
Both profiles start at the empty scope. The host flag is tied to the
presence of a detach statement. Every checked assertion contributes
one event, and no successful writes occur on a complete trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewRangeComposition
open Objects Objects.DataViews Flow.Linear DataViewRange
open DataViewFlow (Trace scriptPlan)
open TypedArrayBrands (V)
variable {h t u : State} {s : Statement} {event : Event} {out : Option Event}
  {xs ys p : DataViewRange.Program} {es : List Event} {strict host : Bool}
  {probe : Probe} {ref : BufferRef} {obj : ObjectId}


structure File (host : Bool) (p : DataViewRange.Program) (es : List Event) (last : State) : Prop where
  linked : requiresHost p = host
  nonempty : p.any observation = true
  execution : Trace (program p) {} es last
  count : es.length = (p.filter observation).length
  clean : ∀ event ∈ es, event.NoWrite

theorem file_iff : File host p es t ↔ Verified host p es t := by
  constructor
  · intro ok
    exact ⟨ok.linked,ok.nonempty,script_iff.mp ok.execution⟩
  · intro ok
    exact ⟨ok.linked,ok.nonempty,script_iff.mpr ok.execution,ok.execution.count,
      fun _ seen => ok.execution.no_write seen⟩

theorem local_only (ok : File false p es t) (ref : BufferRef) : Statement.detach ref ∉ p :=
  (file_iff.mp ok).local_only ref

def PassWith (host strict : Bool) (effective : String) :=
  ∃ a b ts body events last, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ File host body events last

theorem pass_with_iff {effective : String} :
    PassWith host strict effective ↔ DataViewRange.PassWith host strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl file_iff)

def Pass := PassWith false

theorem pass_iff {effective : String} :
    Pass strict effective ↔ DataViewRange.Pass strict effective :=
  pass_with_iff

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : DataViewRange.Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,done⟩ := verified_iff.mp ok
  exact ⟨_,_,_,_,_,_,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr done⟩

end JsProof.Test262.DataViewRangeComposition
