import Test262TrySwitchDispatch
import Test262TryFunctionCaller

/-!
The discriminant is a small integer parameter. The local cell result is reset on every call. The c2 flag lives across calls. A failing guard constructs a Test262Error and increments a monotone observation counter. A finally return cannot conceal this event.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TrySwitch
open TryLoop (Store Slot Stmt Code compile sequence Monitored Safe monitored)
open GeneratorMeta (unpack repack)
abbrev V := TryLoop.Value
abbrev Clause := CaseBlock.Clause Int Stmt

def result := Slot.i
def flag := Slot.c 2
def returned := Slot.x 3

def select (value : Int) : CaseBlock.Selector Store Int V :=
  fun n s => some (.ok (decide (value = n)),s)

def dispatch (value : Int) (cs : List Clause) : Code := fun scope =>
  CaseBlock.run .undef (select value) (fun a => compile a scope) cs

theorem selected {value cs fb s out}
    (ok : CaseBlock.Selected (select value) (B := Stmt) cs fb s out) : s = out.2 := by
  induction ok with
  | exhausted => rfl
  | defer _ ih => exact ih
  | thrown hit => cases hit
  | matched hit =>
    unfold select at hit
    exact congrArg Prod.snd (Option.some.inj hit)
  | miss hit _ ih =>
    unfold select at hit
    exact (congrArg Prod.snd (Option.some.inj hit)).trans ih

theorem safe_fall {scope} {cs : List Clause} {prior s out}
    (ok : CaseBlock.Falls (fun b => compile b scope) cs prior s out) :
    s.failed ≤ out.2.failed := by
  induction ok with
  | complete => exact Nat.le_refl _
  | forward hit _ ih => exact Nat.le_trans (monitored _ scope _ _ hit) ih
  | abrupt hit _ =>
    have h := monitored _ scope _ _ hit
    exact h

theorem safe_switch (v : Int) (cs : List Clause) : Monitored (dispatch v cs) := by
  intro scope s out hit
  cases CaseBlock.run_iff.mp hit with
  | failed test => exact Nat.le_of_eq (congrArg Store.failed (selected test))
  | start test ran =>
    exact Nat.le_trans (Nat.le_of_eq (congrArg Store.failed (selected test)))
      (safe_fall ran)

def give : Code := fun _ s => do
  let v ← s.get result
  pure (.returned v,s)

theorem give_safe : Monitored give := by
  intro scope s out hit
  obtain ⟨_,_,eq⟩ := unpack hit
  cases eq
  exact Nat.le_refl _

structure Guard where
  trigger : Int
  expected : V
  deriving Lean.ToExpr

def Guard.stmt (v : Int) (g : Guard) : Stmt :=
  if v = g.trigger then .branch (.localName .e) .strictUnequal g.expected
    (.simple (.message (.localName .e)))
  else .simple .empty

structure Function where
  init : Int
  clauses : List Clause
  protectedBy : Option (Guard × Guard)
  deriving Lean.ToExpr

def rescue (v : Int) (pair : Guard × Guard) : Stmt :=
  .sequence (pair.1.stmt v) (pair.2.stmt v)

def Function.start (f : Function) (s : Store) := s.put result (.integer f.init)

def Function.body (f : Function) (v : Int) : Code :=
  let block := sequence (dispatch v f.clauses) give
  match f.protectedBy with
  | none => block
  | some pair => TryLoop.protect block (.clause (some .e)) (compile (rescue v pair)) true give

theorem monitored_body (f : Function) (v : Int) : Monitored (f.body v) := by
  have block := TryLoop.monitored_sequence (safe_switch v f.clauses) give_safe
  unfold Function.body
  cases f.protectedBy with
  | none => exact block
  | some pair => exact TryLoop.monitored_protect block (monitored _) give_safe _ _

def Function.invoke (f : Function) (v : Int) (s : Store) :=
  TryFlow.call .undef .undef (f.body v []) none none (f.start s)

def Called (f : Function) (v : Int) (s : Store) (answer : Except V V) (t : Store) :=
  TryFlow.Called .undef .undef (f.body v []) none none (f.start s) answer t

theorem invoke_iff {f : Function} {v s a t} :
    f.invoke v s = some (a,t) ↔ Called f v s a t := TryFlow.call_iff

theorem Called.safe {f v s a t} (hit : Called f v s a t) : s.failed ≤ t.failed := by
  obtain ⟨r,⟨_,_,ran,handler,cleanup⟩,_⟩ := hit
  have le := monitored_body f v [] _ _ ran
  cases handler
  have same := TryFlow.cleaned_iff.mpr cleanup
  have eq := congrArg Prod.snd (Option.some.inj same)
  exact Nat.le_trans le (Nat.le_of_eq (congrArg Store.failed eq))

end JsProof.Test262.TrySwitch
