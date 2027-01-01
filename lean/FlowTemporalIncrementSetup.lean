import FlowTemporalIncrementSource
import FlowTemporalIncrementOperands

/-!
The old nonspread Setup leaves source and date unconstrained. Select
their canonical zero values without changing the pair of temporal
operands, context or heap. For spread, all identifiers are exact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


def normalize (p : TemporalIncrement.Program) (ids : Ids) : Ids :=
  let pair := canonical p.layout ids.source ids.date
  ⟨ids.receiver,ids.other,pair.1,pair.2⟩

def setup (r : Realm) (p : TemporalIncrement.Program) : Code S Ids :=
  (operands r p).bind fun pair =>
    (build r p.layout).bind fun src => .done ⟨pair.1,pair.2,src.1,src.2⟩

theorem normal_ids (valid : Selected p.layout ids.source ids.date) :
    normalize p ids = ids := by
  obtain ⟨a,b,i,d⟩ := ids
  change Selected p.layout i d at valid
  unfold normalize
  cases l : p.layout with
  | spread => rfl
  | direct | smallest =>
    rw [l] at valid
    obtain ⟨rfl,rfl⟩ := valid
    rfl

theorem setup_run (old : Setup r w p ids t) : Runs sys (setup r p) w (normalize p ids) t := by
  obtain ⟨u,operands,src⟩ := old
  exact Runs.bind_iff.mpr ⟨(ids.receiver,ids.other),u,operands_iff.mpr operands,
    Runs.bind_iff.mpr ⟨_,t,build_run src,.done⟩⟩

theorem setup_iff : Runs sys (setup r p) w ids t ↔ Setup r w p ids t ∧ normalize p ids = ids := by
  constructor
  · intro run
    obtain ⟨⟨a,b⟩,u,first,tail⟩ := Runs.bind_iff.mp run
    obtain ⟨⟨src,date⟩,v,next,done⟩ := Runs.bind_iff.mp tail
    cases done
    obtain ⟨made,valid⟩ := build_iff.mp next
    exact ⟨⟨u,operands_iff.mp first,made⟩,normal_ids valid⟩
  · rintro ⟨made,normal⟩
    exact normal ▸ setup_run made

theorem same_start {other : Ids} (a : Setup r w p ids u) (b : Setup r w p other t) :
    normalize p ids = normalize p other ∧ u = t :=
  deterministic (setup_run (sys:=TemporalWorld.system) a) (setup_run b)

theorem normalize_context (pre : Context r w p ids) : Context r w p (normalize p ids) := by
  refine ⟨pre.live,pre.clean,pre.receiver,pre.other,?_⟩
  have source := pre.options
  unfold normalize
  cases l : p.layout with
  | direct | smallest => trivial
  | spread => rw [l] at source; exact source

theorem initial (live : Live r p.site w) (clean : Clean r w) (checked : Checked p)
    (run : Runs sys (setup r p) w ids t) : Context r t p ids ∧ w.extendsHeap t := by
  obtain ⟨base,normal⟩ := setup_iff.mp run
  obtain ⟨other,u,entry,ctx,ext⟩ := TemporalIncrement.setup live clean checked
  obtain ⟨same,rfl⟩ := same_start entry base
  exact ⟨(same.trans normal) ▸ normalize_context ctx,ext⟩

end JsProof.Test262.TemporalIncrementComposition
