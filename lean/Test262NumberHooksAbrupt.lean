import Test262NumberHooksCatch

/-!
The four assertion callbacks call or construct Number on the same two objects. Only thrown Test262Error instances allocate in this projection. Constructor success continuations are arbitrary and none is entered. Each assertion looks up constructor on the same object that escaped conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberHooks
open JsProof.Values JsProof.Objects

structure Invocation where
  site : Site
  construct : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def first : Methods := { value := some .raise }
def second : Methods := { text := some .raise }
def Site.method : Site → Methods | .left => first | .right => second

def requests : List Invocation :=
  [⟨.left,false⟩,⟨.right,false⟩,⟨.left,true⟩,⟨.right,true⟩]

abbrev Create := Number → Memory → Reply

def resume (newTarget : Bool) (create : Create) : Result → Reply
  | (.normal x,h) =>
    if newTarget then create x h else (.normal (.primitive (.number x)),h)
  | (.throwValue v,h) => (.throwValue v,h)
  | (.typeError,h) => (.typeError,h)

def invoke (q : Invocation) (create : Create) (h : Memory) :=
  (attempt q.site q.site.method h).map (resume q.construct create)

theorem no_box {q : Invocation}
    (p : Coerced q.site q.site.method h (.throwValue v,t)) (create : Create) :
    invoke q create h = some (.throwValue v,t) := by
  rw [invoke,attempt_iff.mpr p]
  rfl

structure Throws (q : Invocation) (h : Memory) (id : Nat) (t : Memory) : Prop where
  converted : Coerced q.site q.site.method h (.throwValue (.object id),t)
  fresh : h.node id = none
  object : t.node id = some harnessError
  constructorOf : Get inert t id constructorKey (.object id) 2 (.normal (.object 4),t)
  messageOf : Get inert t id (key "message") (.object id) 1 (.normal (.primitive (.text [])),t)
  log : t.extra = h.extra ++ order q.site q.site.method
  allocated : t.nodes.length = h.nodes.length + 1

inductive Executes (create : Create) : Memory → List Invocation → List ObjectId → Memory → Prop
  | nil (h) : Executes create h [] [] h
  | cons {id : Nat} (thrown : Throws q h id t)
      (propagated : invoke q create h = some (.throwValue (.object id),t))
      (rest : Executes create t qs ids u) :
      Executes create h (q :: qs) (id :: ids) u

theorem Executes.unique {create other : Create}
    (a : Executes create h qs ids t) (b : Executes other h qs more u) :
    ids = more ∧ t = u := by
  induction a generalizing more u with
  | nil => cases b; exact ⟨rfl,rfl⟩
  | cons x _ _ ih =>
    cases b with
    | cons y _ rest =>
      cases x.converted.unique y.converted
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem Executes.no_wrapper (p : Executes create h qs ids t) :
    t.nodes.length = h.nodes.length + qs.length := by
  induction p with
  | nil => rfl
  | cons head _ _ ih => rw [ih,head.allocated,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

def seed := initial first second
def leftExit (h : Memory) := ((record .left .value h).allocate harnessError).2
def rightExit (h : Memory) :=
  ((record .right .string (record .right .baseValue h)).allocate harnessError).2
def finalHeap := rightExit (leftExit (rightExit (leftExit seed)))

theorem four (create : Create) :
    Executes create seed requests [16,17,18,19] finalHeap := by
  have a : Throws ⟨.left,false⟩ seed 16 (leftExit seed) :=
    ⟨attempt_iff.mp rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩
  have b : Throws ⟨.right,false⟩ (leftExit seed) 17 (rightExit (leftExit seed)) :=
    ⟨attempt_iff.mp rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩
  have c : Throws ⟨.left,true⟩ (rightExit (leftExit seed)) 18 (leftExit (rightExit (leftExit seed))) :=
    ⟨attempt_iff.mp rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩
  have d : Throws ⟨.right,true⟩ (leftExit (rightExit (leftExit seed))) 19 finalHeap :=
    ⟨attempt_iff.mp rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩
  exact .cons a (no_box a.converted create)
    (.cons b (no_box b.converted create)
    (.cons c (no_box c.converted create)
    (.cons d (no_box d.converted create) (.nil _))))

theorem four_log : finalHeap.extra =
    [⟨.left,.value⟩,⟨.right,.baseValue⟩,⟨.right,.string⟩,
     ⟨.left,.value⟩,⟨.right,.baseValue⟩,⟨.right,.string⟩] := rfl

end JsProof.Test262.NumberHooks
