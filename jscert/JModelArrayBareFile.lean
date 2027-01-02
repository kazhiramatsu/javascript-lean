import JModelArrayBareCall
import JModelGroupedSource

/-!
Bind the two traces to the fragment tree and to the installed accessors.
Necessity of the static check follows from the concrete post-assignment
reads, even when the initial environment contains predeclared variables.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.BareArray
open Objects ArrayBare
open Test262.ArrayBare (guards grouped readPiece)
variable {p : Test262.ArrayBare.Program} {mode : Bool} {e u : TopLevel.Env} {ks : List Key} {k : Key}
  {s : Site} {ss : List Site}

def Script (mode : Bool) (p : Test262.ArrayBare.Program) (initial : TopLevel.Env) :=
  ∃ declared watched finalEnv, Replay (hoist mode) (p.sites.map Site.name) initial declared ∧
    Replay install guards (declared.target,50) (watched,50+guards.length) ∧
    Invocations mode guards {declared with target := watched} p.sites finalEnv

theorem script_iff : Script mode p e ↔ Test262.ArrayBare.Trace mode p e := by
  constructor
  · rintro ⟨d,w,f,start,set,ran⟩
    exact ⟨d,w,f,hoist_iff.mp start,(installed_iff.mp set).1,
      fun call => CallbackSegment.whole_iff.mp (whole set (by decide) mode call),sequence_iff.mp ran⟩
  · rintro ⟨d,w,f,start,set,_,ran⟩
    exact ⟨d,w,f,hoist_iff.mpr start,installed_iff.mpr ⟨set,rfl⟩,sequence_iff.mpr ran⟩

def Checked (p : Test262.ArrayBare.Program) :=
  ∀ mode (initial : TopLevel.Env), Open initial →
    (∀ k ∈ guards, initial.target.own k = none) → Script mode p initial

theorem checked_iff : Checked p ↔ Test262.ArrayBare.Passed p :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => script_iff

theorem declared_locals (empty : e.locals = [])
    (write : e.declare (.script mode) k .variable = some u) : u.locals = [] := by
  rw [TopLevel.Env.declare,empty] at write
  cases h : (e.target.own k).isNone && e.target.extensible <;> rw [h] at write <;> cases write
  rfl

theorem hoisted_locals (steps : Hoisted mode e ks u) (empty : e.locals = []) : u.locals = [] := by
  induction steps with
  | done => exact empty
  | next write _ ih => exact ih (declared_locals empty write)
  | repeatKey _ _ ih => exact ih empty

theorem assigned_locals {v : Objects.Value} (empty : e.locals = [])
    (write : e.assign (.script mode) k v = some u) : u.locals = [] := by
  unfold TopLevel.Env.assign at write
  rw [empty] at write
  generalize e.target.own k = item at write
  cases item with
  | none => cases write
  | some desc =>
    cases desc with
    | accessor => cases write
    | data _ a b c =>
      cases a <;> cases b <;> cases c <;> cases write
      rfl

theorem disjoint (empty : e.locals = []) (steps : Sequence mode ks e ss u) :
    ∀ a ∈ ss, a.name ∉ ks := by
  induction steps with
  | done => intro _ no; cases no
  | @next current _ _ _ site write call kept _ ih =>
    have after := assigned_locals empty write
    intro a member
    cases member with
    | head =>
      intro watched
      obtain ⟨_,own⟩ := kept site.name watched
      have got := bound_iff.mp (call_iff.mpr call)
      unfold TopLevel.Env.read at got
      rw [after] at got
      generalize current.target.own site.name = field at got own
      cases own
      cases got
    | tail _ member => exact ih after _ member

theorem static_iff : Test262.ArrayBare.verify p = true ↔ Checked p := by
  refine ⟨fun ok => checked_iff.mpr (Test262.ArrayBare.sound ok),?_⟩
  intro ok
  obtain ⟨old,w,_,declared,_,_,steps⟩ := (checked_iff.mp ok).realized false
  have clear := disjoint (e := {old with target := w})
    (hoisted_locals (e:=Test262.ArrayBare.fresh) (u:=old) declared rfl) steps
  rw [Test262.ArrayBare.verify,Values.checked_all]
  intro site member
  rw [Values.checked_all]
  intro name watched
  exact decide_eq_true fun eq => clear site member (eq ▸ watched)

theorem at_site (checked : Checked p) (mode : Bool) (live : Open e)
    (free : ∀ k ∈ guards, e.target.own k = none) {left right : List Site}
    (selected : p.sites = left ++ s :: right) {S : Type} (h : Heap S) (n : Nat) :
    ∃ declared watched before after last,
      Replay (hoist mode) (p.sites.map Site.name) e declared ∧
      Replay install guards (declared.target,50) (watched,50+guards.length) ∧
      Series.Path (Edge mode guards) {declared with target := watched} left before ∧
      Flow.Runs Flow.Linear.machine (assign mode s) before () after ∧
      ArrayLengthVM.Run (reference after mode s.name) h (.normal ⟨.object s.id,.undef⟩,h) ∧
      ArrayLengthVM.Run (collect [] s.args) h (.normal s.args,h) ∧
      Rejected h .undef s.args n s.method ∧ Keeps after guards ∧
      Invocations mode guards after right last := by
  obtain ⟨d,w,last,start,set,ran⟩ := checked mode e live free
  rw [selected] at ran
  obtain ⟨a,b,prior,step⟩ := at_call ran h n
  exact ⟨d,w,a,b,last,start,set,prior,step⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {src : String} :
    Test262.ArrayBare.Staged.Pass mode src ↔
      Files.groupedSource sys s readPiece grouped mode src Checked := by
  rw [Files.grouped_source_iff]
  exact ⟨fun ⟨h,b,is,q,eq,hdr,spelling,parse,run⟩ =>
      ⟨h,b,is,q,eq,hdr,spelling,parse,checked_iff.mpr run⟩,
    fun ⟨h,b,is,q,eq,hdr,spelling,parse,run⟩ =>
      ⟨h,b,is,q,eq,hdr,spelling,parse,checked_iff.mp run⟩⟩

end JsProof.JSCert.Registered.BareArray
