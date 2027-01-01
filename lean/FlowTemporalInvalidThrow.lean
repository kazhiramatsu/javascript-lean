import FlowTemporalInvalidInvoke

/-!
Convert the primitive ISO text first. A successful parse cannot
satisfy this assertion. The throwing path creates a fresh RangeError
and the assertion performs the inherited constructor read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInvalidComposition
open Objects Objects.Temporal TemporalInvalid
open Values (Text)
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalInvalid.Realm} {s : Site} {strict : Bool}
  {p : TemporalInvalid.Program} {v : V} {i j a : ObjectId} {x : Text}

def catchRange (r : TemporalInvalid.Realm) : Code S Unit :=
  (allocate (rangeObject r)).bind fun exception =>
    checkAt 2 exception (key "constructor") (.object r.rangeCtor)

theorem catch_iff : Runs sys (catchRange r) w () t ↔ Caught r w t := by
  rw [catchRange,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,made,after⟩
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
    obtain ⟨read,rfl⟩ := checkAt_iff.mp after
    obtain ⟨fresh,node,internal,_⟩ := World.push_state w (rangeObject r) none
    exact ⟨_,rfl,fresh,node,internal,read⟩
  · rintro ⟨i,raised,_,_,_,read⟩
    unfold raiseRange at raised
    cases raised
    exact ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,checkAt_iff.mpr ⟨read,rfl⟩⟩

def expectThrow (r : TemporalInvalid.Realm) (s : Site) (x : Text) : Code S Unit :=
  seq (ensure (fails s x)) (catchRange r)

theorem failing_iff : fails s x = true ↔
    Denied s x ∧ ∀ k, convert r s x w k = some (raiseRange r w) := by
  constructor
  · intro test
    have bad := denied test
    refine ⟨bad,?_⟩
    intro k
    cases goal : s.goal with
    | none => rw [fails,goal] at test; cases test
    | some g =>
      obtain ⟨_,hit,_⟩ := bad g goal
      rw [convert,goal]
      simp only [hit]
  · rintro ⟨bad,all⟩
    cases goal : s.goal with
    | none =>
      have eq := all (fun _ _ _ t => (.typeError,t))
      rw [convert,goal] at eq
      cases eq
    | some g =>
      obtain ⟨_,hit,_⟩ := bad g goal
      rw [fails,goal]
      change ISO.rejects g x = true
      rw [ISO.rejects,hit]

theorem expect_iff : Runs sys (expectThrow r s x) w () t ↔ Throws r s x w t := by
  rw [expectThrow,test_step,catch_iff,failing_iff (r := r) (w := w)]
  exact ⟨fun ⟨⟨bad,all⟩,seen⟩ => ⟨bad,all,seen⟩,fun ok => ⟨⟨ok.fault,ok.outcome⟩,ok.assertion⟩⟩

theorem expect_trace : Trace (expectThrow r s x) w () t ↔ Throws r s x w t :=
  trace_iff.trans expect_iff

theorem exceptional_state (ok : Throws r s x w t) :
    t = w.push (rangeObject r) none ∧ w.extendsHeap t := by
  obtain ⟨_,eq,_⟩ := ok.assertion
  unfold raiseRange at eq
  cases eq
  exact ⟨rfl,World.push_preserves _ _ _⟩

theorem success_excluded {g : ISO.Goal} {state : ISO.State}
    (goal : s.goal = some g) (good : ISO.inspectFor g x = .ok state) :
    ¬ Trace (expectThrow r s x) w () t := by
  intro ran
  obtain ⟨_,hit,_⟩ := (expect_trace.mp ran).fault g goal
  rw [good] at hit
  cases hit

end JsProof.Test262.TemporalInvalidComposition
