import Test262AnnexCaptureCall

/-!
The callable exported via a Script property or varBinding survives frame release. Once both snapshots hold the assigned number, repeated dynamic invocations leave the references and snapshots stable for every finite call count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexCapture
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)
open AnnexParameter (Slot store Stored stored_iff assertValue asserted_iff)
open AnnexScript (Saved)

def exportRef (h : Home) (s : State) : Option V :=
  match h with
  | .global => get s .global .f
  | .caller => AnnexEval.own s.globals "varBinding"

def Exported (home : Home) (s : State) (ref : Nat) :=
  match home with
  | .global => Cell .global .f s (some (.object ref))
  | .caller => Slot s "varBinding" (.object ref) ∧ s.globals.own (key "f") = none

theorem Exported.read (held : Exported home s ref) : exportRef home s = some (.object ref) := by
  cases home with
  | global => exact AnnexBarrier.Cell.read (home := .global) (x := .f) (s := s) (value := some (.object ref)) held
  | caller => exact Slot.read held.1

theorem Exported.frame (held : Exported home s ref) (g : t.globals = s.globals)
    (l : home = .global → t.locals = s.locals) : Exported home t ref := by
  cases home with
  | global => unfold Exported Cell;rw [g,l rfl];exact held
  | caller => unfold Exported Slot;rw [g];exact held

structure Live (home : Home) (x : Frame) (ret before current : V) : Prop where
  remains : Saved x.state x.ref ret
  first : Slot x.state "initialBV" before
  now : Slot x.state "currentBV" current
  visible : Exported home x.state x.ref

theorem Called.visible (step : Called n q x r y) (held : Exported home x.state x.ref) :
    Exported home y.state y.ref := by
  rw [step.kept]
  cases home with
  | global => exact step.outer (home := .global) (old := some (.object x.ref)) held
  | caller =>
    obtain ⟨_,first,last⟩ := step.effects
    refine ⟨step.capture held.1,?_⟩
    obtain ⟨_,_,_,_,eq⟩ := last
    obtain ⟨_,_,_,_,prev⟩ := first
    rw [eq,prev]
    exact (Objects.Object.own_put_other _ (by decide : key "f" ≠ key "currentBV") _).trans
      ((Objects.Object.own_put_other _ (by decide : key "f" ≠ key "initialBV") _).trans held.2)

theorem Live.called (held : Live h x ret before current) (step : Called n q x r y) :
    r = ret ∧ Live h y ret x.cell (num n) := by
  obtain ⟨_,saved,returned⟩ := step.result held.remains
  obtain ⟨a,b⟩ := step.samples held.first held.now
  exact ⟨returned,saved,a,b,step.visible held.visible⟩

def release (home : Home) (x : Frame) : Frame :=
  match home with
  | .global => x
  | .caller => {x with state := {x.state with locals := {}}}

theorem Live.release (held : Live h x ret before current) :
    Live h (AnnexCapture.release h x) ret before current := by
  cases h with
  | global => exact held
  | caller => exact ⟨held.remains,held.first,held.now,held.visible⟩

theorem release_ref (h : Home) (x : Frame) : (release h x).ref = x.ref := by cases h <;> rfl
theorem release_cell (h : Home) (x : Frame) : (release h x).cell = x.cell := by cases h <;> rfl
theorem release_checked (h : Home) (x : Frame) : (release h x).state.checked = x.state.checked := by
  cases h <;> rfl

def bump (x : Frame) : Frame := {x with state := {x.state with checked := x.state.checked+1}}

theorem Live.bump (held : Live h x ret before current) :
    Live h (AnnexCapture.bump x) ret before current :=
  ⟨held.remains,held.first,held.now,held.visible.frame rfl (fun _ => rfl)⟩

/-- A caller may repeatedly invoke the exported function. The old
captured cell is sampled before assignment on every invocation. -/
inductive Repeat (h : Home) (n : Nat) (ret : V) : Nat → Frame → Frame → Prop
  | nil : Repeat h n ret 0 x x
  | next : exportRef h x.state = some q → Called n q x ret y →
      Repeat h n ret count y z → Repeat h n ret (count+1) x z

theorem Repeat.stable (done : Repeat h n ret count x z) (held : Live h x ret (num n) (num n))
    (cell : x.cell = num n) :
    Live h z ret (num n) (num n) ∧ z.cell = num n ∧ z.ref = x.ref ∧
    z.state.checked = x.state.checked := by
  induction done with
  | nil => exact ⟨held,cell,rfl,rfl⟩
  | next _ step _ ih =>
    have next := (held.called step).2
    rw [cell] at next
    obtain ⟨live,stable,same,count⟩ := ih next step.assigned
    exact ⟨live,stable,same.trans step.kept,count.trans step.frames.2.2.2⟩

theorem available (had : Slot s name old) (v : V) : ∃ t, Stored name v s t :=
  ⟨_,old,true,false,had,rfl⟩

theorem Live.can_call (held : Live h x ret before current) (n : Nat) :
    ∃ y, Called n (.object x.ref) x ret y := by
  obtain ⟨s,first⟩ := available held.first x.cell
  obtain ⟨t,last⟩ := available (held.now.keep first (by decide)) (num n)
  have firstSaved := held.remains.frame first.frames.2.1 first.frames.2.2.1
  have kept := firstSaved.frame last.frames.2.1 last.frames.2.2.1
  exact ⟨⟨x.ref,num n,t⟩,rfl,rfl,rfl,⟨s,first,last⟩,kept.2⟩

theorem Live.repeat (held : Live h x ret before current) (n count : Nat) :
    ∃ y, Repeat h n ret count x y := by
  induction count generalizing x before current with
  | zero => exact ⟨_,.nil⟩
  | succ n' ih =>
    obtain ⟨y,one⟩ := held.can_call n
    obtain ⟨z,later⟩ := ih (held.called one).2
    exact ⟨z,.next held.visible.read one later⟩

end JsProof.Test262.AnnexCapture
