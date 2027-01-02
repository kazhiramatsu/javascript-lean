import FlowClassStringPatternCursorRun

/-! The concrete template uses the acceptance bit and canonical trace.
    The relational theorem remains available on its wider domain.
    A synthetic write witnesses the difference at the next integer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternCursor.CursorFlow
open Objects
open Values (Text Number)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringPatternValues (Table Read last)
open StringPatternValues.ValueFlow (last_iff table table_iff read_exact commands rows_iff run_exact)
open RegExpExec (lastKey)
open RegExpMatch.AccessFlow (assign assign_effect assigned)

theorem outside_limit (h : World) (s : Text) :
    let i := h.nodes.length
    let t := (h.allocate StringFlags.literal).2
    ∃ u, Flow.Runs machine (update false i s (some (.fixed 65536))) t 65536 u ∧
      Read u i lastKey (indexValue 65536) ∧
      ¬ ∃ n z, Flow.Runs machine (update true i s (some (.fixed 65536))) t n z := by
  let i := h.nodes.length
  let t := (h.allocate StringFlags.literal).2
  let d := Descriptor.data (indexValue 65536) true false false
  let o := StringFlags.literal.put lastKey d
  let u := t.setNode i o
  have old : t.node i = some StringFlags.literal := h.node_allocate _
  have changed : Objects.Set getter t i lastKey (indexValue 65536) (.object i) 3
      (.normal true,u) := by
    apply Objects.set_iff.mpr
    rw [Objects.set,search,old]
    change writeData t lastKey (indexValue 65536) (.object i) = _
    rw [writeData,old]
    rfl
  refine ⟨u,write_iff.mpr (.explicit rfl .fixed (Number.natural_exact (by decide)) changed),?_,?_⟩
  · apply Objects.get_iff.mpr
    have now : u.node i = some o := Heap.node_setNode old _
    change Objects.get getter u i lastKey (.object i) 3 = _
    rw [Objects.get,search,now]
    have own : o.own lastKey = some d := Object.own_put ..
    dsimp only
    rw [own]
    rfl
  rintro ⟨n,z,accepted⟩
  obtain ⟨write,small⟩ := update_iff.mp accepted
  cases write with
  | explicit _ val _ _ =>
    cases val
    exact Bool.noConfusion (show false = true from small)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringPatternCursor.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Trace p t

theorem checked_iff {strict effective} :
    CheckedPass strict effective ↔
      ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
        parse ts = some p ∧ check p = true := by
  constructor
  · rintro ⟨a,b,ts,p,t,l,r,w⟩
    exact ⟨a,b,ts,p,l,r,check_iff.mp ⟨t,w⟩⟩
  rintro ⟨a,b,ts,p,l,r,w⟩
  obtain ⟨t,trace⟩ := check_iff.mpr w
  exact ⟨a,b,ts,p,t,l,r,trace⟩

theorem CheckedPass.pass {strict effective}
    (ok : CheckedPass strict effective) : Pass strict effective := by
  obtain ⟨a,b,ts,p,l,r,w⟩ := checked_iff.mp ok
  exact pass_iff.mpr ⟨a,b,ts,p,l,r,verified w⟩

theorem checked_pass {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpScan.lexCut a b body = .ok ts) (read : parse ts = some program)
    (ok : check program = true) : CheckedPass strict (script strict src) :=
  checked_iff.mpr ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,read,ok⟩

end JsProof.Test262.StringPatternCursor.CursorFlow
