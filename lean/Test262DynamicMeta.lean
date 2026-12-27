import Test262DynamicMetaModule
import Test262DynamicArgumentLoad

/-!
The singleton graph must complete the entire synchronous Module program, including initialization of the const binding, before driving the recovery jobs. The linker and the live slots attest the temporal dead zone. Only the executed site installs the extended binding. A reached host import or a failed callback cannot receive a certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicMeta
open ModuleLive (Env slot)
open Objects.Assign (bind_some_iff)

def Consistent (u : Entry) (env : Env) (w : World) : Prop :=
  w = .start env ∨
    (slot ⟨u.owner,u.body.promise⟩ env = some (.direct false none) ∧
     ModuleLive.localRead env ⟨u.owner,u.body.promise⟩ = some (.raised .reference) ∧
     w = active (.start env) u)

theorem throughout {u env db sorted init last}
    (run : ModuleEffects.Runs model [u] db init sorted last)
    (start : Consistent u env init) : Consistent u env last := by
  induction run with
  | done => exact start
  | @next src code before mid _ _ found performed _ ih =>
    obtain ⟨v,member,same,eq⟩ := ModuleEffects.located model found
    rw [List.mem_singleton] at member
    subst v
    subst code
    subst src
    apply ih
    have step := ModuleEffects.Steps.result model performed
    change List.foldlM _ before [u.body] = some mid at step
    rw [List.foldlM_cons] at step
    obtain ⟨_,one,step⟩ := bind_some_iff.mp step
    cases step
    change sync u.owner before u.body = some _ at one
    cases start with
    | inl ready =>
      subst before
      have probe := one
      unfold sync at probe
      obtain ⟨_,allocation,_⟩ := bind_some_iff.mp probe
      have check := tdz allocation
      exact .inr ⟨check.1,check.2,Option.some.inj
        (one.symm.trans (executes (u := u) check.1))⟩
    | inr h =>
      rw [h.2.2] at one
      cases one

structure Result where
  program : Program
  world : World
  job : Pending
  out : Report

def verify (f : Modules.File) : Option Result := do
  guard (decide (Modules.fileFormat f.name = some .javascript))
  let p ← read f.source
  let w ← ModuleEffects.complete model [⟨f.name,p⟩] f.name
  let job ← w.current
  let r ← drive job
  pure ⟨p,w,job,r⟩

def check : List Modules.File → Bool
  | [f] => (verify f).isSome
  | _ => false

structure Ready (f : Modules.File) (r : Result) : Prop where
  format : Modules.fileFormat f.name = some .javascript
  source : Parsed f.source r.program
  sync : ModuleEffects.Evaluated model [⟨f.name,r.program⟩] f.name r.world
  slotBefore : ModuleLive.localRead r.world.slots ⟨f.name,r.program.promise⟩ =
    some (.raised .reference)
  slotAfter : stored r.world ⟨f.name,r.program.promise⟩ = some 0
  next : r.world.current = some r.job
  job : r.job = ⟨failed f.name,listening⟩
  response : drive r.job = some r.out
  finished : r.out = finalReport
  witnessed : Handled f.name

theorem prepared {f result} (ok : verify f = some result) : Ready f result := by
  unfold verify at ok
  obtain ⟨_,format,ok⟩ := bind_some_iff.mp ok
  obtain ⟨p,reads,ok⟩ := bind_some_iff.mp ok
  obtain ⟨w,sync,ok⟩ := bind_some_iff.mp ok
  obtain ⟨job,current,ok⟩ := bind_some_iff.mp ok
  obtain ⟨r,drove,ok⟩ := bind_some_iff.mp ok
  cases ok
  have evaluation := ModuleEffects.complete_sound model sync
  have copy := evaluation
  obtain ⟨env,_,_,_,_,_,run⟩ := copy
  cases throughout run (env := env) (.inl rfl) with
  | inl empty => rw [empty] at current;cases current
  | inr valid =>
    rcases valid with ⟨_,before,eq⟩
    subst w
    have jobEq : job = ⟨failed f.name,listening⟩ := Option.some.inj current.symm
    subst job
    have steps := handled f.name
    exact ⟨of_decide_eq_true (DynamicArgument.guard_ok format),parsed reads,evaluation,
      before,stored_here _ _ _,current,rfl,drove,Option.some.inj (drove.symm.trans steps.driver),steps⟩

def Pass (files : List Modules.File) : Prop :=
  ∃ f r, files = [f] ∧ verify f = some r ∧ Ready f r

theorem sound {files} (h : check files = true) : Pass files := by
  unfold check at h
  split at h
  · rename_i f
    cases ok : verify f with
    | none => rw [ok] at h;cases h
    | some r => exact ⟨f,r,rfl,ok,prepared ok⟩
  · cases h

theorem Ready.observed {f r} (h : Ready f r) :
    r.out.tasks.lookup 0 = some (.settled (failure 14)) ∧
    r.out.calls = [[.scalar .undef]] ∧ r.out.tasks.unhandled = [] ∧ r.out.tasks.queue = [] := by
  rw [h.finished]
  exact ⟨h.witnessed.original,h.witnessed.calls,h.witnessed.quiet⟩

end JsProof.Test262.DynamicMeta
