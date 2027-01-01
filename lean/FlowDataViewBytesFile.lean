import FlowDataViewBytesHistory
import Test262DataViewBytes

/-!
The file starts with empty bindings and an empty history. Every
accepted program performs a checked assertion and an actual write. The
VM preserves the original conservative policy for ambiguous NaN bytes.
The replay results concern the existing fixed-buffer model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBytesComposition
open Objects Objects.DataViews Flow.Linear DataViewBytes
open DataViewFlow (Trace scriptPlan)
open DataViewRange (State Hook)
variable {h t u : World} {s : State} {act : DataViewBytes.Action} {event : Event} {out : Option Event}
  {xs ys p : DataViewBytes.Program} {es pre post : List Event} {strict : Bool}
  {source : DataViewBytes.Source} {a : Access} {w : Update} {v : V}


structure File (p : DataViewBytes.Program) (es : List Event) (last : World) : Prop where
  tests : p.any assertion = true
  writes : last.writes.isEmpty = false
  execution : Trace (program p) {} es last
  final : last.writes = advance es []
  canonical : Admits Update.word last.writes

theorem file_iff : File p es t ↔ Verified p es t := by
  constructor
  · intro ok
    exact ⟨ok.tests,ok.writes,script_iff.mp ok.execution⟩
  · intro ok
    exact ⟨ok.tests,ok.writes,script_iff.mpr ok.run,ok.run.effects.final,ok.canonical⟩

theorem committed (ok : File p es t) :
    ∃ pre a w post before after, es = pre ++ .wrote a w::post ∧
      At p {} pre before (.wrote a w) after post t ∧
      InBounds after.scope a ∧ a.update = some w ∧ after.writes = w::before.writes := by
  obtain ⟨a,w,member,_⟩ := (file_iff.mp ok).committed
  have split : ∃ pre post, es = pre ++ .wrote a w::post := by
    clear ok
    induction member with
    | @head rest => exact ⟨[],rest,rfl⟩
    | tail e _ ih =>
      obtain ⟨xs,ys,rfl⟩ := ih
      exact ⟨e::xs,ys,rfl⟩
  obtain ⟨xs,ys,rfl⟩ := split
  obtain ⟨b,a',here⟩ := at_iff.mp ok.execution
  obtain ⟨safe,updated,_,next,_⟩ := write_at here
  exact ⟨xs,a,w,ys,b,a',rfl,here,safe,updated,next⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ a b ts body events last, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ File body events last

theorem pass_iff {effective : String} :
    Pass strict effective ↔ DataViewBytes.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl file_iff)

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : DataViewBytes.Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,done⟩ := verified_iff.mp ok
  exact ⟨_,_,_,_,_,_,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr done⟩

end JsProof.Test262.DataViewBytesComposition
