import Test262EvalSyntaxRaise

/-!
The two exception observers differ. Assert.throws uses the actual inherited constructor property and the manual catch uses instanceof. Eval cannot capture the caller's loop or return context. The compact checker and the full abrupt transfer are related in both directions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSyntax
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take finish tight textToken numberToken)
open EvalResult (Site Engine Performs)
open JumpEval (realm allocateError)
open GeneratorMeta (World poisonCall)

def seen (viaHelper : Bool) (s : State) (id : Nat) : Bool :=
  if viaHelper then
    match Objects.get poisonCall s.world.heap id (key "constructor") (.object id) 12 with
    | some (.normal (.object 0),_) => true
    | _ => false
  else decide (s.world.instanceTest (.object id) 0 = some true)

def Accepted (viaHelper : Bool) (s : State) (id : Nat) :=
  if viaHelper then
    ∃ h, Objects.Get poisonCall s.world.heap id (key "constructor") (.object id) 12
      (.normal (.object 0),h)
  else s.world.instanceTest (.object id) 0 = some true

theorem seen_iff {viaHelper s id} : seen viaHelper s id = true ↔ Accepted viaHelper s id := by
  cases viaHelper with
  | false =>
    change decide (_ = some true) = true ↔ _ = some true
    exact decide_eq_true_iff
  | true =>
    change (match Objects.get poisonCall s.world.heap id (key "constructor") (.object id) 12 with
      | some (.normal (.object 0),_) => true | _ => false) = true ↔ ∃ h, _
    constructor
    · intro h
      split at h
      · exact ⟨_,Objects.get_iff.mpr (by assumption)⟩
      · cases h
    · rintro ⟨after,hit⟩
      rw [Objects.get_iff.mp hit]
      rfl

structure Event where
  reason : Candidate
  error : Nat

def Task.after (p : Task) (s : State) :=
  { (p.site.before s).raised with localI := s.localI }

/-- The compact checker uses the exact abrupt projection. The full control
interpreter and the skipped continuations appear in Checked.execution. -/
def step (s : State) (p : Task) : Option (Event × State) := do
  guard (available s p)
  let q ← diagnose p.text
  let id := (p.site.before s).error
  guard (seen p.site.throwsCheck (p.site.before s).raised id)
  pure (⟨q,id⟩,p.after s)

structure Checked (caller : Bool) (s : State) (p : Task) (event : Event) (t : State) : Prop where
  invoked : available s p = true
  parsing : diagnose p.text = some event.reason
  violation : Evidence p.site.context p.text event.reason
  fresh : (p.site.before s).world.heap.node event.error = none
  exactId : event.error = (p.site.before s).error
  execution : protect p.site (attempt caller p) s =
    some (.thrown (.object event.error),(p.site.before s).raised)
  compared : Accepted p.site.throwsCheck (p.site.before s).raised event.error
  resumed : t = p.after s

variable {caller : Bool} {s t : State} {p : Task} {event : Event}

theorem step_iff (caller : Bool) : step s p = some (event,t) ↔ Checked caller s p event t := by
  constructor
  · intro ok
    obtain ⟨_,ready,ok⟩ := unpack ok
    obtain ⟨q,bad,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    exact ⟨ScopeEval.allowed ready,bad,evidence bad _,(no_store _).2.1,rfl,
      bypass bad caller s,seen_iff.mp (ScopeEval.allowed valid),rfl⟩
  · rintro ⟨ready,bad,_,_,id,_,valid,post⟩
    obtain ⟨q,i⟩ := event
    dsimp only at id
    subst i t
    have valid := seen_iff.mpr valid
    exact repack (show _ = some () by simp [guard,ready])
      (repack bad (repack (show _ = some () by simp [guard,valid]) rfl))

theorem Checked.preserved (ok : Checked caller s p event t) :
    t.global = (p.site.before s).global ∧ t.localI = s.localI ∧
    t.world.heap.node event.error = some JumpEval.instanceObject ∧
    GeneratorMeta.Chain t.world.heap 1 event.error 12 true ∧
    ∀ i o, (p.site.before s).world.heap.node i = some o → t.world.heap.node i = some o := by
  rw [ok.resumed,ok.exactId]
  exact ⟨rfl,rfl,(no_store _).2.2⟩

theorem Checked.globalLoop (ok : Checked caller s p event t) (nested : p.site = .nested) :
    t.global.own (key "i") = some (.data (num 0) true true false) ∧
    t.global.own (key "j") = some (.data (num 0) true true false) := by
  rw [ok.preserved.1,nested]
  exact initialLoop _

theorem Checked.beforeAssignment (ok : Checked caller s p event t) (target : p.site = .target) :
    t.global = s.global := by rw [ok.preserved.1,target]; rfl

end JsProof.Test262.EvalSyntax
