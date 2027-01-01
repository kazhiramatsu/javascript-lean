import FlowFrames

/-!
Modular total correctness for mutually recursive declarations. The
measure sees the callee declaration, heap, receiver and full argument
list at the call. No guessed maximum stack depth is part of a contract.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

abbrev Measure := Decl → Heap → Val → List Val → Nat

/-- Capabilities offered to a body by the induction hypothesis. They
apply to any dynamically resolved invocation on smaller inputs. -/
structure Smaller (m : Module) (cs : Contracts) (rank : Measure) (bound : Nat) : Prop where
  invoke : ∀ {id fn c s r args}, Module.functionAt m id = some fn →
    contractAt cs id = some c → c.pre s.heap r args → rank fn s.heap r args < bound →
    wp (guarded m cs) (.send (.invoke id r args)) (c.ensures s r args) s

structure Ranked (m : Module) (cs : Contracts) (rank : Measure)
    (fn : Decl) (c : Contract) : Prop where
  named : c.name = fn.name
  live : c.live m
  body : ∀ h r args, c.pre h r args → Smaller m cs rank (rank fn h r args) →
    wp (guarded m cs) (Act.finishCall (execList m fn.body))
      (fun out t => c.post h r args out t.heap) ⟨h,[Env.params fn.params args],r⟩

inductive Ranking (m : Module) (cs : Contracts) (rank : Measure) :
    Module → Contracts → Prop where
  | nil : Ranking m cs rank [] []
  | cons : Ranked m cs rank fn c → Ranking m cs rank rest tail →
      Ranking m cs rank (fn :: rest) (c :: tail)

variable {m fs : Module} {cs ds : Contracts} {rank : Measure}
  {fn : Decl} {c : Contract} {i : Nat}

theorem Satisfies.ranked (sat : Satisfies m cs fn c) :
    Ranked m cs rank fn c :=
  ⟨sat.named,sat.live,fun h r args ok _ => sat.body h r args ok⟩

theorem Ranking.lookup (group : Ranking m cs rank fs ds)
    (found : Module.entryAt fs i = some fn) (listed : Module.entryAt ds i = some c) :
    Ranked m cs rank fn c := by
  induction group generalizing i with
  | nil => cases found
  | cons lower _ ih =>
    cases i with
    | zero =>
      cases found
      cases listed
      exact lower
    | succ i => exact ih found listed

theorem Ranking.smaller (all : Ranking m cs rank m cs) (bound : Nat) :
    Smaller m cs rank bound := by
  induction bound with
  | zero =>
    constructor
    intro id fn c s r args found listed ok lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    constructor
    intro id fn c s r args found listed pre less
    have checked : Ranked m cs rank fn c := by
      cases id with
      | zero => cases found
      | succ j => exact all.lookup (i := j) found listed
    apply wp.send_iff.mpr
    refine ⟨(permit_iff found listed checked.named).mpr pre,?_⟩
    change wp _ (expand m (.invoke id r args)) _ _
    rw [expand,found]
    apply wp.enter.mpr
    have calls : Smaller m cs rank (rank fn s.heap r args) := by
      constructor
      intro _ _ _ _ _ _ f g p lt
      exact ih.invoke f g p (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ less))
    apply (checked.body s.heap r args pre calls).consequence
    intro out t post
    exact ⟨post,rfl,rfl⟩

theorem Ranked.close (one : Ranked m cs rank fn c) (all : Ranking m cs rank m cs) :
    Satisfies m cs fn c :=
  ⟨one.named,one.live,fun h r args pre => one.body h r args pre (all.smaller _)⟩

theorem Ranking.checks (group : Ranking m cs rank fs ds) (all : Ranking m cs rank m cs) :
    Checks m cs fs ds := by
  induction group with
  | nil => exact .nil
  | cons one _ ih => exact .cons (one.close all) ih

theorem Ranking.verified (all : Ranking m cs rank m cs)
    (nonempty : m ≠ []) (distinct : (m.map Decl.name).Nodup) : Verified m cs :=
  ⟨nonempty,distinct,all.checks all⟩

theorem Runs.argumentsCons {sys : Machine} {s u t : World}
    {e : Expr} {v : Val} {es : List Expr} {vs : List Val}
    (one : Runs sys (eval m e) s (.ok v) u)
    (more : Runs sys (arguments m es) u (.ok vs) t) :
    Runs sys (arguments m (e :: es)) s (.ok (v :: vs)) t := by
  rw [arguments]
  apply one.thenDo
  exact more.thenDo .done

theorem Runs.callOperand {sys : Machine} {s u z w t : World}
    {expr : Expr} {target : Operand} {es : List Expr} {vs : List Val} {v : Val}
    (reference : Runs sys (evaluate m expr) s (.ok target) u)
    (get : Runs sys (target.get m) u (.ok (.object i)) z)
    (args : Runs sys (arguments m es) z (.ok vs) w)
    (call : Runs sys (.send (.invoke i target.receiver vs)) w (.ok v) t) :
    Runs sys (evaluate m (.call expr es)) s (.ok (.value v)) t := by
  rw [evaluate]
  apply reference.thenDo
  apply Runs.rvalue
  rw [callTarget]
  exact get.thenDo (args.thenDo call)

theorem Runs.callValue {sys : Machine} {s u z w t : World}
    {expr : Expr} {target : Operand} {es : List Expr} {vs : List Val} {v : Val}
    (reference : Runs sys (evaluate m expr) s (.ok target) u)
    (get : Runs sys (target.get m) u (.ok (.object i)) z)
    (args : Runs sys (arguments m es) z (.ok vs) w)
    (call : Runs sys (.send (.invoke i target.receiver vs)) w (.ok v) t) :
    Runs sys (eval m (.call expr es)) s (.ok v) t :=
  Runs.value (Runs.callOperand reference get args call)

theorem Runs.namedCall {sys : Machine} {s u t : World}
    {name : String} {es : List Expr} {vs : List Val} {v : Val}
    (lookup : Module.lookup m s name = some (.object i))
    (args : Runs sys (arguments m es) s (.ok vs) u)
    (call : Runs sys (.send (.invoke i .undef vs)) u (.ok v) t) :
    Runs sys (eval m (.call (.ident name) es)) s (.ok v) t := by
  refine Runs.callValue (target := .ref (.localVar name)) (u := s) .done ?_ args call
  change Runs sys (Act.localValue m name) s _ s
  apply Runs.read
  rw [Module.lookup_iff.mp lookup]
  exact .done

end JsProof.Flow
