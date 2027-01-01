import FlowControl

/-!
Total-correctness rule for an unbounded number of iterations. A variant
indexes the invariant independently of the evaluator budget. The update
expression in a for loop is executed on continue, and skipped on break.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
namespace Loop

abbrev Invariant := Nat → World → Prop

def smaller (inv : Invariant) (n : Nat) (t : World) : Prop :=
  ∃ k, k < n ∧ inv k t

def back (sys : Machine) (m : Module) (update : Option Expr)
    (inv : Invariant) (n : Nat) (post : Post World Reply) (s : World) : Prop :=
  match update with
  | none => smaller inv n s
  | some expr => wp sys (eval m expr) (fun
      | .ok _, t => smaller inv n t
      | .error e, t => post (.error e) t) s

def transfer (sys : Machine) (m : Module) (update : Option Expr)
    (inv : Invariant) (n : Nat) (post : Post World Reply) : Post World (Exit Unit)
  | .ok _, s | .error .nextLoop, s => back sys m update inv n post s
  | .error .breakLoop, s => post (.ok .undef) s
  | .error e, s => post (.error e) s

def step (sys : Machine) (m : Module) (body : Stmt) (update : Option Expr)
    (inv : Invariant) (n : Nat) (post : Post World Reply) : Post World Reply
  | .error e, s => post (.error e) s
  | .ok v, s =>
    if truth v then wp sys (exec m body) (transfer sys m update inv n post) s
    else post (.ok .undef) s

variable {m : Module} {cs : Contracts} {test : Expr} {body : Stmt} {update : Option Expr}
  {s : World} {n : Nat} {inv : Invariant} {post : Post World Reply}
  {sys : Machine}

theorem back_edge
    (again : ∀ w, smaller inv n w →
      wp sys (.send (.iterate test body update)) post w)
    (h : back sys m update inv n post s) :
    wp sys (loopTail m test body update) post s := by
  cases update with
  | none => exact again s h
  | some expr =>
    rw [loopTail,wp.thenDo]
    rw [back] at h
    apply h.consequence
    rintro (e|v) t ok
    · exact ok
    · exact again t ok

theorem unfold_once
    (again : ∀ w, smaller inv n w →
      wp sys (.send (.iterate test body update)) post w)
    (check : wp sys (eval m test) (step sys m body update inv n post) s) :
    wp sys (iteration m test body update) post s := by
  rw [iteration,wp.thenDo]
  apply check.consequence
  rintro (e|v) t hit
  · exact hit
  · rw [step] at hit
    cases truthEq : truth v with
    | false =>
      rw [truthEq] at hit
      change wp sys (if !truth v then _ else _) _ _
      rw [truthEq]
      exact wp.done.mpr hit
    | true =>
      rw [truthEq] at hit
      change wp sys (if !truth v then _ else _) _ _
      rw [truthEq]
      change wp sys ((exec m body).bind _) _ _
      apply wp.bind_iff.mpr
      change wp sys (exec m body) _ _ at hit
      apply hit.consequence
      rintro (abrupt|token) u out
      · cases abrupt with
        | nextLoop => exact back_edge again out
        | _ => exact wp.done.mpr out
      · exact back_edge again out

theorem total
    (progress : ∀ k w, inv k w →
      wp (guarded m cs) (eval m test) (step (guarded m cs) m body update inv k post) w)
    (initial : inv n s) :
    wp (guarded m cs) (.send (.iterate test body update)) post s := by
  suffices ∀ bound k w, k < bound → inv k w →
      wp (guarded m cs) (.send (.iterate test body update)) post w from
    this _ n s (Nat.lt_succ_self _) initial
  intro bound
  induction bound with
  | zero => exact fun _ _ lt => False.elim (Nat.not_lt_zero _ lt)
  | succ bound ih =>
    intro k w lt ok
    apply wp.send_iff.mpr
    refine ⟨trivial,unfold_once ?_ (progress k w ok)⟩
    rintro u ⟨j,smaller,holds⟩
    exact ih j u (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt)) holds

theorem exit_loop {target : Post World (Exit Unit)}
    (done : wp sys (.send (.iterate test body none))
      (fun out t => target (out.map fun _ => ()) t) s) :
    wp sys (exec m (.loop test body)) target s := by
  rw [exec,Act.discard,wp.thenDo]
  apply done.consequence
  rintro (e|v) t ok
  · exact ok
  · exact wp.done.mpr ok

end Loop
end JsProof.Flow
