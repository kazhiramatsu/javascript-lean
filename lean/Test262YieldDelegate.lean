import Test262YieldDelegateDriver

/-!
A successful bound Script has a derivation for each request, a host trace for every delegated path, and real equalities for every SameValue assertion. Executing a declaration without exercising the generator cannot pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

inductive Step (h : Memory) : Instruction → Action → Prop where
  | basic {c t} : Command.ordinary h c = some t → Step h (.basic c) ([],t)
  | request {n obs t d out} :
    Requested h n (obs,t) → Driver.accept t d obs.outcome = some out →
    Step h (.ask d n) ([.request d obs],out)
  | same {a b x y t r} : Term.eval h a = some (x,t) → Term.eval t b = some (y,r) →
    x = y → Step h (.compare a b) ([.same x y],r)

inductive Ran : Memory → List Command → Action → Prop where
  | nil : Ran h [] ([],h)
  | cons {c : Command} : Step h c.instruction (xs,t) → Ran t cs (ys,r) →
    Ran h (c :: cs) (xs ++ ys,r)

theorem allowed {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by
  cases b with
  | true => rfl
  | false => cases ok

theorem step_sound {h i out} (ok : perform h i = some out) : Step h i out := by
  cases i with
  | basic c =>
    rw [perform] at ok
    obtain ⟨t,ran,ok⟩ := unpack ok
    cases ok; exact .basic ran
  | ask d n =>
    rw [perform] at ok
    obtain ⟨⟨obs,t⟩,called,ok⟩ := unpack ok
    obtain ⟨r,done,ok⟩ := unpack ok
    cases ok; exact .request (requested called) done
  | compare a b =>
    rw [perform] at ok
    obtain ⟨⟨x,t⟩,left,ok⟩ := unpack ok
    obtain ⟨⟨y,r⟩,right,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    exact .same left right ((Test262.Properties.same_iff x y).mp (allowed same))

theorem run_sound {h cs r} (ok : run h cs = some r) : Ran h cs r := by
  induction cs generalizing h r with
  | nil => cases ok; exact .nil
  | cons c rest ih =>
    rw [run] at ok
    obtain ⟨⟨xs,t⟩,step,ok⟩ := unpack ok
    obtain ⟨⟨ys,r⟩,tail,ok⟩ := unpack ok
    cases ok; exact .cons (step_sound step) (ih tail)

def Program.Success (p : Program) : Prop :=
  ∃ h r, p.initial = some h ∧ Ran h p.commands r ∧ observed r.1 = true

theorem execute_sound {p : Program} {r} (ok : p.execute = some r) :
    ∃ h, p.initial = some h ∧ Ran h p.commands r ∧ observed r.1 = true := by
  rw [Program.execute] at ok
  obtain ⟨h,init,ok⟩ := unpack ok
  obtain ⟨out,ran,ok⟩ := unpack ok
  obtain ⟨_,seen,ok⟩ := unpack ok
  cases ok
  exact ⟨h,init,run_sound ran,allowed seen⟩

theorem success {p : Program} (ok : p.check = true) : p.Success := by
  rw [Program.check] at ok
  cases done : p.execute with
  | none => rw [done] at ok; cases ok
  | some r =>
    obtain ⟨h,witness⟩ := execute_sound done
    exact ⟨h,r,witness⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,success ok⟩
end JsProof.Test262.YieldDelegate
