import JPreservationLoopCount
import JPreservationLabelExample
import JPreservationBranchExample

/-!
Concrete closed-label loops. The labelled break carries the previous
expression value. Throwing bodies defer the visible exit until both
their handler and finalizer have completed.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

def plain := ls [emptyLab]
def targetedLabels (key : T) := ls [Labeled.named key,emptyLab]
def literalLoop (b : Bool) (p : T) := loop plain (Branch.literal b).val p
def labeledLoop (k : E .t_string) (tail : List Stmt) :=
  Labeled.wrap k.val (loop (targetedLabels k.val) (Branch.literal true).val
    (Sequence.block (Labeled.series k tail)))

variable {cfg : Input} {s c l e p v t r out : T}
variable {st : St} {cx : Ctx} {key : E .t_string}

theorem plain_source : Source (.seq .t_label) plain := .cons .emptyLabel .nil

theorem plain_typed : Has (.seq .t_label) plain :=
  has_op (.group6 .sym47) (.cons .nullary (.cons (@F.nil_0 .t_label).property .nil))
    (Sequence.singleton_list (Source.clean .emptyLabel))

theorem labeled_source (name : Name l) : Source (.seq .t_label) (targetedLabels l) :=
  .cons (.node rfl (.group13 .label_string_1) r303 (.args (.text name) .noArgs)) plain_source

theorem labeled_typed (name : Name l) : Has (.seq .t_label) (targetedLabels l) :=
  has_op (.group6 .sym47) (.cons (Labeled.named_label name).typed (.cons plain_typed .nil))
    (compute_eq r47 (both_ok (Labeled.named_label name).clean plain_source.clean) rfl)

theorem literal_ready {b : Bool} (test : Branch.Test cfg s c (Branch.literal b).val t b)
    (source : Source .t_stat p) (typed : Has .t_stat p) :
    Ready s c plain (Branch.literal b).val p emptyRV :=
  ⟨⟨plain_source,test.source,source,plain_typed,test.expression,typed⟩,
    test.state,test.start,test.context,test.env,.empty⟩

theorem idle (bridge : Projects (Execution.Derives cfg)) (state : StateOK st.val)
    (context : Context st.val cx.val) (source : Source .t_stat p) (typed : Has .t_stat p) :
    Effect cfg st.val cx.val (literalLoop false p) st.val (result "normal" emptyRV) := by
  have test := Branch.literal_test (s := st) (c := cx) bridge state context false
  exact (Schedule.halt test).effect (literal_ready test source typed)

theorem raised (bridge : Projects (Execution.Derives cfg))
    (body : Effect cfg st.val cx.val p t (result "throw" v)) :
    Effect cfg st.val cx.val (literalLoop true p) t (result "throw" v) := by
  have test := Branch.literal_test (s := st) (c := cx) bridge body.state body.context true
  have step : Iteration cfg st.val cx.val (Branch.literal true).val p t (result "throw" v) :=
    ⟨_,test,body⟩
  exact (Schedule.escape step (l := plain) rfl).effect (literal_ready test body.source body.statement)

theorem save_nonempty (value : Value s v) (k : String) (lab old : T) :
    update old (result k v lab) = v := by
  change (if asVal v == emptyRV then old else asVal v) = v
  rw [Value_asVal value]
  apply ite_eq_right
  intro test
  have bad := (T.beq_iff _ _).mp test
  obtain ⟨_,rfl⟩ := value.raw
  cases bad

theorem break_exit (k v : T) :
    mode (targetedLabels k) (result "break" v (Labeled.named k)) = .exit := by
  have yes : targeted (targetedLabels k) (result "break" v (Labeled.named k)) = true := by
    change [Labeled.named k,emptyLab].contains (Labeled.named k) = true
    rw [List.contains_cons,(T.beq_iff _ _).mpr rfl]
    rfl
  unfold mode skip stop
  rw [yes]
  rfl

theorem break_effect (bridge : Projects (Execution.Derives cfg))
    (state : StateOK st.val) (context : Context st.val cx.val) (name : Name key.val)
    (tail : List Stmt) (source : ∀ item ∈ tail, Source .t_stat item.val) :
    Effect cfg st.val cx.val (labeledLoop key tail) st.val (result "normal" (cx.val.atN 2)) := by
  have test := Branch.literal_test (s := st) (c := cx) bridge state context true
  have block := Labeled.carried (st := st) (cx := cx) (key := key) bridge state context name tail source
  have ready : Ready st.val cx.val (targetedLabels key.val) (Branch.literal true).val
      (Sequence.block (Labeled.series key tail)) emptyRV :=
    ⟨⟨labeled_source name,test.source,block.effect.source,labeled_typed name,test.expression,
      block.effect.statement⟩,state,st.property,context,cx.property,.empty⟩
  have step : Iteration cfg st.val cx.val (Branch.literal true).val
      (Sequence.block (Labeled.series key tail)) st.val
      (result "break" (cx.val.atN 2) (Labeled.named key.val)) :=
    ⟨_,test,block.effect⟩
  have finished := (Schedule.finish step (break_exit key.val _)).effect ready
  rw [save_nonempty context.receiver] at finished
  have labelled := Labeled.label name finished
  rw [Labeled.if_miss (by rfl)] at labelled
  exact labelled

theorem repeat_target (labs label v : T) (present : labs.args.contains label = true) :
    mode labs (result "continue" v label) = .again := by
  have hit : skip labs (result "continue" v label) = true := present
  exact ite_eq_left hit

theorem forward_other (labs label v : T) (miss : labs.args.contains label = false) :
    mode labs (result "continue" v label) = .propagate := by
  have absent : targeted labs (result "continue" v label) = false := miss
  unfold mode skip stop
  rw [absent]
  rfl

theorem resume (ready : Ready s c l e p v) {u fresh lab : T}
    (step : Iteration cfg s c e p u (result "continue" fresh lab))
    (matched : l.args.contains lab = true) :
    Runs cfg s c (head l e p v) out ↔
      Runs cfg u c (head l e p (update v (result "continue" fresh lab))) out := by
  rw [step.runs_iff ready]
  unfold follows
  rw [repeat_target _ _ _ matched]

end JsProof.JSCert.Typed.Invariant.Loop
