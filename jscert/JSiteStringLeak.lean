import JSiteStringAlloc
import JTIntro

/-!
A typed counterexample at the actual string continuation. The witness
uses the initial state and is clean according to defined. It is not
asserted that a whole parsed program has this behavior. The new operation
guard excludes this witness without inspecting the answer state.
-/
namespace JsProof.JSCert.Typed.NoSymbols.StringBox
open Concrete Objects Total Invariant ReferenceCases
set_option maxRecDepth 18000
set_option maxHeartbeats 5400000
set_option backward.match.sparseCases false
set_option Elab.async false

def request (s : State) := F.spec_construct_string_2_1 (F.out_ter_2 s F.lit1)
def answer (s : State) (i : Int) := F.out_ter_2 s (box i)

theorem requested {s : State} {c : Typed.Context} (hs : StateOK s.val)
    (hc : Invariant.Context s.val c.val) :
    Invariant.At s.val c.val .t_ext_expr (request s).val := by
  apply entered hs hc
  let term := finish s (show E .t_value from F.lit1)
  have good : Code s.val .t_out term.val := by
    have rawVal : term.val = T.node "out_ter" [s.val,result "normal" (units [])] :=
      rawFinish s hs.clean _ (.primitive (.text [])) string_eq
    rw [rawVal]
    exact .out (.terminated hs (.normal (.value (.primitive
      (.string [] ⟨(by intro _ h; cases h),by decide⟩)))))
      (.inr ⟨fun _ h => h,fun _ h => h,fun _ h => h⟩)
  have eq : (request s).val = T.node "spec_construct_string_2" [term.val] :=
    node_eq (k:="spec_construct_string_2") (xs:=[term.val]) r668 (by simp [good.clean hs])
  rw [eq]
  exact .node (.group21 .spec_construct_string_2_1) r668 (.args good .noArgs)

theorem answered {s : State} (h : s.val.ok = true) (i : Int) :
    (answer s i).val = .node "out_ter" [s.val,result "normal" (box i).val] := by
  apply rawFinish s h _ (.object (i.toNat+65536))
  exact compute_eq (xs:=[(box i).val]) (k:="value_object") r1015 (by simp [box,loc,T.ok]) rfl

def marker : E .t_attributes := ⟨.attr extra,extra_typed⟩
def key : E .t_string := ⟨units [120],.utf16 _ (by simp)⟩

theorem queried {t : State} {o e : T} {i : Int} (eq : t.val = image o e i)
    (ok : t.val.ok = true) :
    holds (F.object_property_4 t (box i) key (F.Some_1 marker)) := by
  have mark : (F.Some_1 marker).val = present (.attr extra) :=
    node_eq (xs:=[.attr extra]) (k:="Some") r70 (by simp [T.ok])
  have got : getObj t.val (box i).val = written.val := by
    rw [eq]
    exact read_after (putKey o (box i).val bad.val) e i written.val
  change op {} "object_property" [t.val,(box i).val,units [120],(F.Some_1 marker).val] = _
  rw [mark]
  apply compute_eq r356 (by simp [ok,box,loc,T.ok,units,present])
  unfold compute
  rw [tested,got]
  change some (flag (opt T.attr (installed.own (.string [120])) == present (.attr extra))) = _
  rw [extra_after_length]
  change some (flag (present (.attr extra) == present (.attr extra))) = _
  rw [(T.beq_iff _ _).mpr rfl]
  rfl

def Witness (cfg : Input) (s : State) (c : Typed.Context) : Prop :=
  ∃ i t, let g := Judgment.expr s c (request s) (answer t i)
         InputOK g ∧ Typed.Derives cfg g ∧ defined g = true ∧ ¬ After g ∧ ¬ OutputOK g ∧
         holds (F.object_property_4 t (box i) key (F.Some_1 marker))

theorem accepted (cfg : Input) {s : State} {c : Typed.Context} (hs : StateOK s.val)
    (hc : Invariant.Context s.val c.val) :
    Witness cfg s c := by
  obtain ⟨o,e,i,eq,_,_⟩ := Stored.Frame.isLive (Stored.typed s.property) hs.clean
  let last := completed (s:=s) (o:=o) (e:=e) (i:=i) hs.clean eq
  let g := Judgment.expr s c (request s) (answer last i)
  have live := requested (s:=s) (c:=c) hs hc
  have denied : ¬ Free last.val := by
    rw [show last.val = image o e i from completed_eq _ _]
    exact image_dirty _ _ _
  have ok : last.val.ok = true := by
    rw [show last.val = image o e i from completed_eq _ _]
    exact image_ok (show (frame o e i).ok = true from by rw [← show s.val = frame o e i from eq]; exact hs.clean)
  have result := answered ok i
  have blocked : ¬ After g := by
    change ¬ Free (answer last i).val
    rw [result]
    exact fun h => denied (Free.part h 0)
  refine ⟨i,last,live,?_,?_,blocked,(fun out => blocked (from_output out)),
    queried (o:=o) (e:=e) (completed_eq hs.clean eq) ok⟩
  · exact Typed.Derives.red_spec_construct_string_2 s s (initialWrite hs.clean eq) last c (box i)
      F.lit1 bad first second third fourth fifth (sixth _ _) (seventh _ _)
  · apply Site.Visible.combine (g:=g) (entry:=⟨hs.clean,live.cleanContext,live.cleanCode⟩)
    change (answer last i).val.ok = true
    rw [result]
    simp [Concrete.result,emptyLab,T.ok,atom,box,loc,asVal,ok]

theorem initialAccepted (cfg : Input) :
    Witness cfg F.state_initial_0 (F.execution_ctx_initial_1 F.false_0) :=
  accepted (s:=F.state_initial_0) (c:=F.execution_ctx_initial_1 F.false_0) cfg
    initial_typed_state (initial_typed_context (v:=false) rfl)

theorem excluded : ¬ Execution.canonicalStringBox F.lit1 bad := by
  intro h
  have eq : bad.val = atObject raw :=
    (congrArg Subtype.val (show bad = standard from h)).trans standard_at
  have props := congrArg (fun a : T => a.atN 0) eq
  change T.obj dirty = T.obj raw at props
  have probe := congrArg (fun o => o.own (.string [120])) (T.obj.inj props)
  cases probe

end JsProof.JSCert.Typed.NoSymbols.StringBox
