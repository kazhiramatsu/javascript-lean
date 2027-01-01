import FlowBindStages
import FlowConstructionRun

/-!
ECMA-262 §13.3.9. Evaluation of a chain alternates a GetValue with
one guarded operation. The receiver is fixed by the incoming reference
and survives all argument effects. A cut returns the state just after
GetValue and skips the entire remaining suffix. References are
preserved on the other path, including across parentheses.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow

namespace OptionalChain
variable {m : Module} {sys : Machine} {s u t : World} {base : Operand}
  {link : ChainLink} {links : List ChainLink} {out : Exit Operand} {v : Val}

/-- A single link after the guard. Every effect has a separate world.
In particular, a failed call still observes its argument effects. -/
def ActionTaken (sys : Machine) (m : Module) (base : Operand) (v : Val) (s : World) :
    ChainLink → Exit Operand → World → Prop
  | .get _ k, r, t => r = .ok (.ref (.member v (keyValue k))) ∧ t = s
  | .index _ e, r, t =>
    Follows sys s (eval m e) (fun k u z w => z = .ok (.ref (.member v k)) ∧ w = u) r t
  | .privateGet _ name, r, t =>
    Follows sys s (Brand.owner name) (fun id u z w => z = .ok (.ref (.hidden v id name)) ∧ w = u) r t
  | .call _ args, r, t =>
    Follows sys s (arguments m args) (fun vs u z w =>
      Follows sys u (Act.invoke v base.receiver vs) (fun x q a b => a = .ok (.value x) ∧ b = q) z w) r t

theorem action_iff :
    Runs sys (chainAction m base.receiver link v) s out t ↔
      ActionTaken sys m base v s link out t := by
  cases link with
  | get =>
    rw [chainAction,ActionTaken]
    exact Runs.done_iff.trans (and_congr eq_comm eq_comm)
  | index =>
    rw [chainAction,ActionTaken]
    apply Runs.then_iff
    intro _ _ _ _
    exact Runs.done_iff.trans (and_congr eq_comm eq_comm)
  | privateGet =>
    rw [chainAction,ActionTaken]
    apply Runs.then_iff
    intro _ _ _ _
    exact Runs.done_iff.trans (and_congr eq_comm eq_comm)
  | call guarded args =>
    rw [chainAction,ActionTaken,rvalue]
    -- Extract both exits before wrapping the normal result.
    constructor
    · intro ran
      obtain ⟨tag,w,both,wrap⟩ := Runs.bind_iff.mp ran
      obtain ⟨a,u,params,invoke⟩ := Runs.bind_iff.mp both
      cases a with
      | error e => cases invoke; cases wrap; exact .inl ⟨e,params,rfl⟩
      | ok vs =>
        refine .inr ⟨vs,u,params,?_⟩
        cases tag with
        | error e => cases wrap; exact .inl ⟨e,invoke,rfl⟩
        | ok x => cases wrap; exact .inr ⟨x,_,invoke,rfl,rfl⟩
    · rintro (⟨e,params,rfl⟩ | ⟨vs,u,params,h⟩)
      · exact (params.bind (b := .error e) .done).bind .done
      · rcases h with ⟨e,invoke,rfl⟩ | ⟨x,w,invoke,rfl,rfl⟩
        · exact (params.thenDo invoke).bind .done
        · exact (params.thenDo invoke).thenDo .done

def Trace (sys : Machine) (m : Module) :
    List ChainLink → Operand → World → Exit Operand → World → Prop
  | [], base, s, out, t => out = .ok base ∧ t = s
  | link :: tail, base, s, out, t =>
    Follows sys s (base.get m) (fun x u r w =>
      if link.guarded && nullish x then r = .ok (.value .undef) ∧ w = u
      else (∃ e, ActionTaken sys m base x u link (.error e) w ∧ r = .error e) ∨
        ∃ p z, ActionTaken sys m base x u link (.ok p) z ∧ Trace sys m tail p z r w) out t

theorem trace_iff :
    Runs sys (chainLinks m base links) s out t ↔ Trace sys m links base s out t := by
  induction links generalizing base s out t with
  | nil =>
    rw [chainLinks,Trace]
    exact Runs.done_iff.trans (and_congr eq_comm eq_comm)
  | cons link tail ih =>
    rw [chainLinks,chainStep,Trace]
    apply Runs.then_iff
    intro x u r w
    cases link.guarded && nullish x with
    | true => exact Runs.done_iff.trans (and_congr eq_comm eq_comm)
    | false =>
      refine (Runs.then_iff (next := Trace sys m tail) (fun _ _ _ _ => ih)).trans ?_
      exact or_congr (exists_congr fun _ => and_congr action_iff Iff.rfl)
        (exists_congr fun _ => exists_congr fun _ => and_congr action_iff Iff.rfl)

end OptionalChain

variable {m : Module} {sys : Machine} {s u t : World} {e : Expr}
  {link : ChainLink} {links : List ChainLink} {out : Exit Operand}

theorem Runs.chain_iff :
    Runs sys (evaluate m (.chain e links)) s out t ↔
      Follows sys s (evaluate m e) (OptionalChain.Trace sys m links) out t := by
  rw [evaluate]
  exact Runs.then_iff (fun _ _ _ _ => OptionalChain.trace_iff)

variable {x : Val} {u' w z : World} {o : Operand} {k : Key} {r : Reply}

theorem Runs.chain_continue (ref : Runs sys (evaluate m e) s (.ok o) u)
    (read : Runs sys (o.get m) u (.ok x) w)
    (go : (link.guarded && nullish x) = false)
    (action : Runs sys (chainAction m o.receiver link x) w (.ok p) z)
    (tail : Runs sys (chainLinks m p links) z out t) :
    Runs sys (evaluate m (.chain e (link :: links))) s out t := by
  rw [evaluate]
  apply ref.thenDo
  rw [chainLinks,chainStep]
  apply read.thenDo
  rw [go]
  exact action.thenDo tail

theorem Runs.chain_cut (got : Runs sys (eval m e) s (.ok x) u)
    (guarded : link.guarded = true) (missing : nullish x = true) :
    Runs sys (evaluate m (.chain e (link :: links))) s (.ok (.value .undef)) u := by
  obtain ⟨tag,w,ref,read⟩ := Runs.bind_iff.mp got
  cases tag with
  | error => cases read
  | ok o =>
    rw [evaluate]
    apply ref.thenDo
    rw [chainLinks,chainStep]
    apply Runs.thenDo read
    rw [guarded,missing]
    exact .done

theorem Runs.optional_get (got : Runs sys (eval m e) s (.ok x) u)
    (live : nullish x = false) (k : Key) :
    Runs sys (evaluate m (.chain e [.get true k])) s (.ok (.ref (.member x (keyValue k)))) u := by
  obtain ⟨tag,w,ref,read⟩ := Runs.bind_iff.mp got
  cases tag with
  | error => cases read
  | ok =>
    apply Runs.chain_continue ref read (by exact live) (p := .ref (.member x (keyValue k))) (z := u)
    · exact .done
    · exact .done

/-- A method may be supplied by a getter or super reference. The
function and receiver are determined before any of the argument
effects, even if those effects overwrite the original property. -/
theorem Runs.optional_call {args : List Expr} {vs : List Val} {y : Val}
    (ref : Runs sys (evaluate m e) s (.ok o) u)
    (read : Runs sys (o.get m) u (.ok x) w) (live : nullish x = false)
    (params : Runs sys (arguments m args) w (.ok vs) z)
    (invoke : Runs sys (Act.invoke x o.receiver vs) z (.ok y) u')
    (tail : Runs sys (chainLinks m (.value y) links) u' out t) :
    Runs sys (evaluate m (.chain e (.call true args :: links))) s out t := by
  refine Runs.chain_continue ref read live ?_ tail
  rw [chainAction]
  exact (params.thenDo invoke).rvalue

theorem Runs.optional_delete (got : Runs sys (eval m e) s (.ok x) u)
    (guarded : link.guarded = true) (missing : nullish x = true) :
    Runs sys (eval m (.delete (.chain e (link :: links)))) s (.ok (flag true)) u := by
  rw [eval,evaluate,Runs.force_bind_iff]
  exact (got.chain_cut guarded missing).thenDo .done

end JsProof.Flow
