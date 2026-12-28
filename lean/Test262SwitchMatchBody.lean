import Test262SwitchMatchValue

/-!
The nested switch consumes its own break before resuming the outer statement list. Assignments are checked binary64 integer operations. Both levels preserve all initialized globals and monotonically extend the allocation range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchMatch
open TryLoop (Stmt)
open TryFlow (Action Outcome)
open GeneratorMeta (unpack repack)

abbrev Simple := CaseBlock.Clause Key Stmt

inductive Body where
  | update (p : Stmt)
  | nested (inside : List Simple) (tail : Stmt)
  deriving Lean.ToExpr

abbrev Clause := CaseBlock.Clause Key Body

def execute (p : Stmt) : Action State TryLoop.Value := fun s => do
  let (r,cells) ← TryLoop.compile p [] s.cells
  pure (r,{s with cells})

def proceed (tail : Stmt) (prior : Outcome State TryLoop.Value) :
    Option (Outcome State TryLoop.Value) := do
  match prior.1 with
  | .normal none => execute tail prior.2
  | .normal (some v) => pure (TryFlow.restore v (← execute tail prior.2))
  | _ => pure prior

def body (x : V) : Body → Action State TryLoop.Value
  | .update p => execute p
  | .nested inside tail => fun s => do
    proceed tail (← CaseBlock.run .undef (selector x) execute inside s)

theorem nested_iff {x inside tail s out} :
    body x (.nested inside tail) s = some out ↔
    ∃ u, CaseBlock.Execution .undef (selector x) execute inside s u ∧
      proceed tail u = some out := by
  constructor
  · intro h
    obtain ⟨u,ran,rest⟩ := unpack h
    exact ⟨u,CaseBlock.run_iff.mp ran,rest⟩
  · rintro ⟨u,ran,rest⟩
    exact repack (CaseBlock.run_iff.mpr ran) rest

theorem nested_break {x inside tail s t out prior slot}
    (chose : CaseBlock.Selected (selector x) inside [] s (.ok prior,t))
    (first : CaseBlock.Falls execute prior .undef t (.normal (some slot),out)) :
    body x (.nested inside tail) s = proceed tail (.normal (some slot),out) := by
  change (CaseBlock.run .undef (selector x) execute inside s >>= proceed tail) = _
  rw [CaseBlock.run_iff.mpr (.start chose first)]
  rfl

structure Frame (s t : State) : Prop where
  fresh : s.fresh ≤ t.fresh
  x : s.x = t.x
  n : s.n = t.n

theorem Frame.refl (s : State) : Frame s s := ⟨Nat.le_refl _,rfl,rfl⟩
theorem Frame.trans {s t u} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨Nat.le_trans a.fresh b.fresh,a.x.trans b.x,a.n.trans b.n⟩

theorem Frame.misses {s t i} (same : Frame s t) (old : i < s.fresh) (n : Nat) :
    selector (.object i) (.box n) t = some (.ok false,(t.alloc n).2) := by
  have fresh := new_identity t n i (Nat.lt_of_lt_of_le old same.fresh)
  change some ((Except.ok (GeneratorMeta.strict (.object i) (t.alloc n).1) : Except TryLoop.Value Bool),(t.alloc n).2) = _
  rw [fresh.1]

theorem selector_frame {x a s out} (hit : selector x a s = some out) :
    Frame s out.2 := by
  cases a with
  | term a =>
    obtain ⟨_,_,eq⟩ := unpack hit
    cases eq
    exact .refl _
  | box n =>
    cases hit
    exact ⟨Nat.le_succ _,rfl,rfl⟩
  | isNaN =>
    cases hit
    exact ⟨Nat.le_refl _,rfl,rfl⟩

theorem selected_frame {B} {cs : List (CaseBlock.Clause Key B)} {x fb s out}
    (hit : CaseBlock.Selected (selector x) cs fb s out) : Frame s out.2 := by
  induction hit with
  | exhausted => exact .refl _
  | defer _ ih => exact ih
  | matched h | thrown h => exact selector_frame h
  | miss h _ ih => exact (selector_frame h).trans ih

abbrev Keeps {B : Type} (act : B → Action State TryLoop.Value) :=
  ∀ b s r, act b s = some r → Frame s r.2

theorem keeps_execute : Keeps execute := by
  intro b s r hit
  obtain ⟨⟨_,_⟩,_,eq⟩ := unpack hit
  cases eq
  exact ⟨Nat.le_refl _,rfl,rfl⟩

theorem run_frame {B : Type} {act : B → Action State TryLoop.Value} {cs x s out}
    (keep : Keeps act)
    (ok : CaseBlock.Execution .undef (selector x) act cs s out) : Frame s out.2 := by
  have suffix {picked : List (CaseBlock.Clause Key B)} {v w result} (hit : CaseBlock.Falls act picked v w result) :
      Frame w result.2 := by
    induction hit with
    | complete => exact .refl _
    | forward stepped _ ih => exact (keep _ _ _ stepped).trans ih
    | abrupt stepped _ =>
      have bound := keep _ _ _ stepped
      exact bound
  cases ok with
  | failed h => exact selected_frame h
  | start test hit => exact (selected_frame test).trans (suffix hit)

theorem keeps_body (x : V) : Keeps (body x) := by
  intro b s out hit
  cases b with
  | update p => exact keeps_execute p s out hit
  | nested inside tail =>
    obtain ⟨⟨r,t⟩,called,rest⟩ := nested_iff.mp hit
    have ft := run_frame keeps_execute called
    cases r with
    | normal slot =>
      cases slot with
      | none => exact ft.trans (keeps_execute _ _ _ rest)
      | some v =>
        obtain ⟨_,done,eq⟩ := unpack rest
        cases eq
        have bound := keeps_execute _ _ _ done
        exact ft.trans bound
    | _ => cases rest;exact ft

end JsProof.Test262.SwitchMatch
