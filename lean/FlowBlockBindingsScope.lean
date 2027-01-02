import FlowBlockBindingsPrimitive
import FlowSeries

/-!
Each lexical binder reserves one address. Entering a catch additionally
initializes its binding before the handler sees it. Every completion
restores the previous chain, including throws, returns and jumps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockBindingsComposition
open Flow.Linear
open GeneratorMeta (V)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
open BlockBindings (State Cmd Op Exit Binder Literal restore)
open EvalLexical (select)
variable {s t u : State} {cmd : Cmd} {op : Op} {c : Exit} {x : String} {v : V}
  {p : BlockBindings.Program} {strict : Bool}

variable {ds es : List Binder} {start : Code State Unit} {a b : Work}
def enter := Flow.Series.compile reserve

theorem enter_eq (ds s) : store (enter ds) s = some (s.openBlock ds) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    change store ((reserve d).bind fun _ => enter ds) s = _
    rw [store_prefix (reserve_eq ..)]
    exact ih _

theorem enter_append : Trace (enter (ds ++ es)) s () t ↔
    ∃ u, Trace (enter ds) s () u ∧ Trace (enter es) u () t :=
  Flow.Series.trace_append

def catchEntry (x : String) (v : V) : Code State Unit :=
  (reserve ⟨x,false⟩).bind fun _ =>
    (init x v).bind fun _ => modify fun t => {t with log := .caught x v :: t.log}

theorem catchEntry_eq (x v s) :
    store (catchEntry x v) s = some (BlockBindings.catcher s x v) := by
  rw [catchEntry,store_prefix (reserve_eq ..),store_then,init_eq]
  rw [BlockBindings.initialized s ⟨x,false⟩ v];rfl

theorem visible (entry : Trace (catchEntry x v) s () u) :
    Trace (load x) u v u ∧ Trace (site x) u s.env.next u := by
  obtain rfl := Option.some.inj ((store_trace.mp entry).symm.trans (catchEntry_eq ..))
  obtain ⟨read,addr⟩ := BlockBindings.handler_entry s x v
  constructor
  · rw [Trace,trace_iff,load_eq,read];rfl
  · rw [Trace,trace_iff,site_eq,addr];rfl

def withinFrame (start : Code State Unit) (body : Work) : Work :=
  .read fun outer => start.bind fun _ => body.bind fun exit => .read fun inner =>
    .write (restore outer inner) (.done exit)

theorem withinFrame_eq (start body s) :
    effect (withinFrame start body) s =
      (store start s >>= fun m => effect body m >>= fun pair =>
        some (pair.1,restore s pair.2)) := by
  rw [withinFrame,effect,resume]
  apply continue_eq
  intro m; rw [sequence];rfl

theorem withinFrame_iff : Trace (withinFrame start a) s c t ↔
    ∃ m u, Trace start s () m ∧ Trace a m c u ∧ t = restore s u := by
  rw [Trace,trace_iff,withinFrame_eq]
  constructor
  · intro path
    obtain ⟨m,entry,path⟩ := GeneratorMeta.unpack path
    obtain ⟨⟨exit,u⟩,body,path⟩ := GeneratorMeta.unpack path
    cases path
    exact ⟨m,u,store_trace.mpr entry,trace_iff.mpr body,rfl⟩
  · rintro ⟨m,u,entry,body,rfl⟩
    exact GeneratorMeta.repack (store_trace.mp entry)
      (GeneratorMeta.repack (trace_iff.mp body) rfl)

def follow (a b : Work) : Work :=
  a.bind fun exit => if exit.isNormal then b else .done exit

theorem follow_iff : Trace (follow a b) s c t ↔
    (∃ u, Trace a s .normal u ∧ Trace b u c t) ∨
       Trace a s c t ∧ c.isNormal = false := by
  rw [follow,bind_iff]
  constructor
  · rintro ⟨exit,u,path,endPath⟩
    cases h : exit.isNormal with
    | false =>
      rw [h,ite_eq_right (by decide : false ≠ true)] at endPath
      obtain ⟨rfl,rfl⟩ := done_iff.mp endPath
      exact .inr ⟨path,h⟩
    | true =>
      cases exit <;> try cases h
      exact .inl ⟨u,path,endPath⟩
  · rintro (⟨u,left,right⟩|⟨left,abrupt⟩)
    · exact ⟨.normal,u,left,right⟩
    · refine ⟨c,t,left,?_⟩
      rw [abrupt,ite_eq_right (by decide : false ≠ true)]
      exact done_iff.mpr ⟨rfl,rfl⟩

end JsProof.Test262.BlockBindingsComposition
