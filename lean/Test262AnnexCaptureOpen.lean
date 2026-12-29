import Test262AnnexCaptureLive

/-!
A declaration creates one lexical function object. Publication copies that exact reference, and the wrapper snapshots it before any user call. Both names initially identify the same object. Subsequent lexical writes do not alter the outer cell.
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

def slots : Home → List String
  | .global => ["initialBV","currentBV"]
  | .caller => ["initialBV","currentBV","varBinding"]

def seed (h : Home) : Option State := do
  let g ← AnnexParameter.declare (slots h) {}
  pure {globals := g}

def capture (home : Home) (i : Nat) (u : State) : Option State :=
  match home with
  | .global => some u
  | .caller => store "varBinding" (.object i) u

def start (p : Program) : Option Frame := do
  let s ← seed p.home
  let t ← prepare p.home [] p.block.form s
  let u ← enterBlock p.home [] p.block t
  let .object i ← get u p.home .f | none
  let outer ← capture p.home i u
  pure ⟨i,(enter t p.block.result).localF,outer⟩

structure Opened (p : Program) (s t u : State) (x : Frame) : Prop where
  declared : seed p.home = some s
  prepared : AnnexEval.Aliases .absent p.home false (names [] p.block.form) s t
  publish : Entered p.home [] p.block t u
  reference : get u p.home .f = some (.object x.ref)
  frame : x.cell = (enter t p.block.result).localF
  caller : match p.home with
    | .global => x.state = u
    | .caller => Stored "varBinding" (.object x.ref) u x.state

theorem start_iff : start p = some x ↔ ∃ s t u, Opened p s t u x := by
  constructor
  · intro ok
    obtain ⟨s,a,ok⟩ := unpack ok
    obtain ⟨t,b,ok⟩ := unpack ok
    obtain ⟨u,c,ok⟩ := unpack ok
    obtain ⟨v,d,ok⟩ := unpack ok
    cases v with
    | object i =>
      obtain ⟨_,e,eq⟩ := unpack ok
      cases eq
      refine ⟨_,_,_,a,prepare_iff.mp b,enter_iff.mp c,d,rfl,?_⟩
      cases h : p.home with
      | global => rw [h] at e;exact (Option.some.inj e).symm
      | caller => rw [h] at e;exact stored_iff.mp e
    | _ => cases ok
  · rintro ⟨s,t,u,done⟩
    refine repack done.declared (repack (prepare_iff.mpr done.prepared)
      (repack (enter_iff.mpr done.publish) (repack done.reference ?_)))
    have last := done.caller
    have captured : capture p.home x.ref u = some x.state := by
      cases e : p.home <;> rw [e] at last
      · exact stored_iff.mpr last
      · exact congrArg some last.symm
    exact repack captured (by rw [← done.frame];rfl)

theorem opening (ok : seed h = some s) :
    Cell h .f s none ∧ s.checked = 0 ∧ Slot s "initialBV" .undef ∧
    Slot s "currentBV" .undef ∧ (h = .caller → Slot s "varBinding" .undef) := by
  cases h with
  | caller => cases ok;exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,fun _ => rfl⟩
  | global => cases ok;exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,fun eq => nomatch eq⟩

theorem stays (had : Slot s name v) (installed : AnnexEval.Installed home b s t)
    (diff : key name ≠ key "f") : Slot t name v := by
  cases home with
  | caller => unfold Slot;rw [installed.isolated rfl];exact had
  | global =>
    obtain ⟨_,write,eq⟩ := unpack installed.frame
    obtain ⟨_,_,_,_,rfl⟩ := AnnexEval.overwrite_iff.mp write
    cases eq
    exact (Objects.Object.own_put_other _ diff _).trans had

theorem Opened.copy (ok : Opened p s t u x) :
    AnnexEval.Installed p.home p.block.result t u ∧
    x.ref = (allocate t p.block.result).1 ∧ x.cell = .object x.ref := by
  cases ok.publish with
  | keep _ no => exact False.elim (no (fun _ h => nomatch h))
  | publish _ _ installed =>
    have eq := Option.some.inj (ok.reference.symm.trans installed.target)
    exact ⟨installed,Objects.Value.object.inj eq,ok.frame.trans eq.symm⟩

theorem Opened.live (ok : Opened p s t u x) :
    Live p.home x p.block.result.value .undef .undef ∧
      get x.state p.home .f = some (.object x.ref) ∧ x.state.checked = 0 := by
  obtain ⟨cell,n,left,right,last⟩ := opening ok.declared
  obtain ⟨made,ref,_⟩ := ok.copy
  have ready := AnnexScript.installed made
  rw [← ref] at ready
  have left' := stays (left.aliases ok.prepared (by intro k;cases k <;> decide)) made (by decide)
  have right' := stays (right.aliases ok.prepared (by intro k;cases k <;> decide)) made (by decide)
  have initial := cell.initialized ok.prepared
  have eligible : Eligible [] .f := fun _ h => nomatch h
  rw [ite_eq_left (AnnexBarrier.main_iff.mpr eligible)] at initial
  have existsF := initial.published ok.publish eligible
  rw [← ok.frame,ok.copy.2.2] at existsF
  have count := made.unchanged.trans (ok.prepared.count.trans n)
  have kept := ok.caller
  cases h : p.home with
  | global =>
    rw [h] at existsF kept
    exact ⟨⟨ready.frame (congrArg State.functions kept) (congrArg State.returns kept),
      by rw [kept];exact left',by rw [kept];exact right',by rw [kept];exact existsF⟩,
      by rw [kept];exact existsF.read,by rw [kept];exact count⟩
  | caller =>
    have saved := stays ((last h).aliases ok.prepared (by intro k;cases k <;> decide)) made (by decide)
    rw [h] at existsF kept
    have current := Stored.cell kept existsF (by decide)
    exact ⟨⟨ready.frame kept.frames.2.1 kept.frames.2.2.1,left'.keep kept (by decide),
      right'.keep kept (by decide),saved.store kept,current.2⟩, current.read,
      kept.frames.2.2.2.trans count⟩

end JsProof.Test262.AnnexCapture
