import JModelImmutableAtomicGate

/-!
The VM checks the whole constructor list for each feature combination.
Write rejection quantifies over arbitrary machine continuations. Notify
instead runs two observable conversions and returns the nonshared count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableAtomicFile
open Test262 Test262.TypedImmutableAtomic
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Immutable (World)
open AtomicAccess (Location Request Fault)
open AsyncMachine (Ends)
open ImmutableAtomicGate (perform later enter blocked invoke_iff)
open TypedImmutableGate (slots full)

variable {p : TypedImmutableAtomic.Program} {e : Element} {w : World}

def Attempt (p : TypedImmutableAtomic.Program) (e : Element) (w : World) :=
  (writeClaim p ∧ ∀ {S A : Type} (request : Request S)
    (resume : Location → Flow.Linear.Code S (Except Fault A)) (s : S),
    Ends (perform p.op (slots e 8) w (.object 3) request resume) s (.error .typeError) s) ∨
  (notifyClaim p ∧ Waitable e ∧ Coerced p.index p.operand [] ∧
    Ends (perform .notify (slots e 8) w (.object 3)
      (indexRequest p.index) (later (finishNotify (countRequest p.operand))))
      (realm []) (.ok ⟨⟨full e 8 1,0,0⟩,.finite 1,0⟩) (realm [p.index,p.operand]))

theorem observe (built : Ready e 8 w) : Attempt p e w ↔ Observed p e w := by
  constructor
  · rintro (⟨write,done⟩|⟨read,lane,hooks,ran⟩)
    · exact .denied write (fun request resume s =>
        invoke_iff.mp (done request (later resume) s))
    · exact .returned read ⟨lane,hooks,invoke_iff.mp ran⟩
  · intro got
    cases got with
    | denied write _ => exact .inl ⟨write,blocked built write.1⟩
    | returned read done =>
      exact .inr ⟨read,done.lane,done.hooks,invoke_iff.mpr done.returned⟩

theorem order {S : Type} {n : Nat} {s u : S} {index : Request S} {count : ConvertCount S}
    {got : Receipt} (built : Ready e n w) (yes : Waitable e) :
    Ends (perform .notify (slots e n) w (.object 3) index (later (finishNotify count)))
        s (.ok got) u ↔
      ∃ i t num, index s = (.ok i,t) ∧ i < n ∧ count t = (.ok num,u) ∧
        got = ⟨(AtomicAccess.Checked.mk (full e n 1) n).loc i,AtomicNotify.normalize num,0⟩ :=
  invoke_iff.trans (notified_iff built yes)

def Evidence (p : TypedImmutableAtomic.Program) :=
  (∀ f : TypedArrayFamily.Features, f.immutable = true →
    TypedImmutableGate.selected f = [.immutable]) ∧
  ∀ f16 i64 u64 e, e ∈ enrolled p.op f16 i64 u64 →
    (8 * e.bytes < 2^53 ∧ 8 * e.bytes ≤ 64) ∧
    Ready e 8 (setup e 8) ∧ Attempt p e (setup e 8)

theorem evidence_iff : Evidence p ↔ Passed p := by
  constructor
  · rintro ⟨factory,cases⟩
    refine ⟨factory,fun f i u => TypedArrayFamily.visits_iff.mpr ?_⟩
    intro e member
    obtain ⟨size,ready,result⟩ := cases f i u e member
    exact ⟨size,ready,(observe ready).mp result⟩
  · intro ok
    refine ⟨ok.factories,fun f i u e h => ?_⟩
    have run := TypedArrayFamily.visits_iff.mp (ok.visited f i u) e h
    exact ⟨run.allocation,run.view,(observe run.view).mpr run.observation⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    TypedImmutableAtomic.Pass strict src ↔ Accepted sys s lexAll parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨t,p,h,r,ok⟩ => ⟨t,p,h,r,evidence_iff.mpr ok⟩,
    fun ⟨t,p,h,r,ok⟩ => ⟨t,p,h,r,evidence_iff.mp ok⟩⟩

end JsProof.JSCert.Registered.ImmutableAtomicFile
