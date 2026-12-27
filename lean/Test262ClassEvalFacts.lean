import Test262ClassEval

/-!
An exact criterion for a successful SyntaxError assertion at any
reached eval site. A declaration that merely creates a delayed field
arrow need not trigger its contextual error. Both the occurrence in the
inner Script and the call reaching it are required.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.FieldEval
open Values Objects

inductive Trigger (p : Program) : Point → Prop
  | immediate : p.decl.init.position = .field → Trigger p .field
  | constructor : p.decl.init.position ≠ .field → p.decl.gate = .constructor →
      Trigger p .constructor
  | publicArrow : p.decl.init.position ≠ .field → p.decl.gate = .none →
      p.decl.hidden = false → p.driver.select = .call → Trigger p .publicCall
  | method : p.decl.init.position ≠ .field → p.decl.gate = .method true flag →
      p.decl.hidden = true → p.driver.select = .call → Trigger p .method

theorem rejected_later {s site why} {p : Payload} (notNow : p.position ≠ .field)
    (bad : Violation p.context p.code why) :
    later s p site false = some (.syntaxError site why bad) := by
  obtain ⟨out,ran,err⟩ := (perform_error (setup := s) (site := site) (p := p) (why := why)).mpr bad
  cases out with
  | syntaxError phase feature violation =>
    cases err
    rw [later,ran]
    cases pos : p.position with
    | field => exact False.elim (notNow pos)
    | nested flag => cases flag <;> rfl
    | _ => rfl
  | _ => cases err

theorem rejected_constructor {s why} {c : Class}
    (notNow : c.init.position ≠ .field) (gate : c.gate = .constructor)
    (bad : Violation c.init.context c.init.code why) :
    construct s c = some (.syntaxError .constructor why bad) := by
  have init : initField s c.init = some (.normal .deferred false) := by
    rw [initField]
    cases pos : c.init.position with
    | field => exact False.elim (notNow pos)
    | _ => rfl
  rw [construct,init]
  change finishConstruction s c .deferred false = _
  rw [finishConstruction,gate]
  change (later s c.init .constructor false >>= fun out =>
    some (out.map (fun _ => Slot.deferred))) = _
  rw [rejected_later notNow bad]
  rfl

theorem Trigger.at_site {p site why} (active : Trigger p site)
    (bad : Violation p.decl.init.context p.decl.init.code why) :
    p.run = some ⟨false,.syntaxError site why bad⟩ := by
  cases active with
  | immediate now => exact before_access now bad
  | constructor later ctor =>
    rw [Program.run,rejected_constructor later ctor bad]
    rfl
  | publicArrow wait gate pub action =>
    have notCtor : p.decl.gate ≠ .constructor := by rw [gate]; intro h; cases h
    rw [Program.run,delayed wait notCtor,action]
    have hit : publicCall p.setup p.decl .deferred false =
        some (.syntaxError .publicCall why bad) := by
      rw [publicCall,pub]
      change (later p.setup p.decl.init .publicCall false >>= fun out =>
        some (out.map Product.datum)) = _
      rw [rejected_later wait bad]
      rfl
    change (publicCall p.setup p.decl .deferred false >>= fun out =>
      some (Trace.mk false out)) = _
    rw [hit]
    rfl
  | @method flag wait gate priv action =>
    have notCtor : p.decl.gate ≠ .constructor := by rw [gate]; intro h; cases h
    rw [Program.run,delayed wait notCtor,action]
    have hit : publicCall p.setup p.decl .deferred false =
        some (.syntaxError .method why bad) := by
      rw [publicCall,priv,gate]
      change (later p.setup p.decl.init .method false >>= fun out =>
        some (out.map (fun v => if flag then v.datum else some .undef))) = _
      rw [rejected_later wait bad]
      rfl
    change (publicCall p.setup p.decl .deferred false >>= fun out =>
      some (Trace.mk false out)) = _
    rw [hit]
    rfl

theorem syntax_exact {p site required expected} (active : Trigger p site)
    (mode : (!Modes.includes required true || p.strictOK) = true)
    (goal : p.driver.goal = .syntax expected) :
    p.check required = true ↔
      (∃ why, Violation p.decl.init.context p.decl.init.code why) ∧
      (∀ flag, expected = some flag → flag = false) := by
  constructor
  · intro ok
    have valid : p.success (required.includes true) :=
      Program.sound ok (by cases required <;> rfl)
    obtain ⟨_,_,reason,_,_,occurred,blocked,_,flags⟩ := valid.syntax goal
    exact ⟨⟨reason,occurred,blocked⟩,flags⟩
  · rintro ⟨⟨reason,violation⟩,flags⟩
    rw [Program.check,mode,active.at_site violation,goal]
    change agrees false expected = true
    exact (agrees_iff _ _).mpr (fun b h => (flags b h).symm)

theorem deferred_not_triggered {p : Program}
    (late : p.decl.init.position ≠ .field) (noCtor : p.decl.gate ≠ .constructor)
    (noCall : p.driver.select = .object) :
    p.run = some ⟨false,.normal none false⟩ := by
  rw [Program.run,delayed late noCtor,noCall]
  rfl
end JsProof.Test262.Classes.FieldEval
