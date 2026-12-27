import Test262DynamicInvokeQueue

/-!
Run the body of each assert.throws and keep the effects preceding the synchronous TypeError. The linked namespace is shared. The pending ids and the request list both grow by exactly one per successful assertion. Every admitted name must match the single supplied dependency.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicInvoke
open DynamicActive (Batch Request Reply submit capability prepare respond)
open Values (Text)

def basic : DynamicSyntax.Tail := ⟨false,false⟩

def valid (path : String) (p : Probe) : Bool :=
  decide (Modules.Parse.ascii p.path = some path)

def send (s : Batch) (p : Probe) := (submit (.literal p.path) s).2

def process (s : Batch) : List Probe → Batch
  | [] => s
  | p :: ps => process (send s p) ps

-- The callee is evaluated once, before ArgumentListEvaluation.
-- assert.throws returns only after matching the constructor on the
-- synchronous exception. The import promise remains live.
structure Caught (strict : Bool) (s : Batch) (p : Probe) (t : Batch) : Prop where
  grammar : Negative.Imports.Permitted strict basic.site
  issued : capability (.literal p.path) basic s = some (s.tasks.fresh,t)
  newPromise : t.tasks.lookup s.tasks.fresh = some (.pending [])
  evaluated : invoke (.promise s.tasks.fresh) (.ok (arguments s.tasks.fresh p.args)) = .typeError
  caught : DynamicOption.sameCtor .type .type = true

inductive Asserts (strict : Bool) : Batch → List Probe → Batch → Nat → Prop where
  | done : Asserts strict s [] s 0
  | next : Caught strict s p t → Asserts strict t ps u n → Asserts strict s (p :: ps) u (n+1)

theorem caught (strict : Bool) (s : Batch) (p : Probe) : Caught strict s p (send s p) := by
  obtain ⟨err,ok⟩ := type_error s.tasks.fresh p.args
  exact ⟨basic.permitted strict,DynamicActive.dispatched _ _ _,s.tasks.allocated,err,ok⟩

theorem asserts (strict : Bool) (s : Batch) (ps : List Probe) :
    Asserts strict s ps (process s ps) ps.length := by
  induction ps generalizing s with
  | nil => exact .done
  | cons p ps ih => exact .next (caught strict s p) (ih (send s p))

theorem count (s : Batch) (ps : List Probe) :
    (process s ps).tasks.fresh = s.tasks.fresh + ps.length := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [process,ih,List.length_cons]
    change s.tasks.fresh + 1 + ps.length = _
    rw [Nat.add_assoc,Nat.add_comm 1]

structure Ready (path : String) (s : Batch) : Prop where
  quiet : Quiet s.tasks
  size : s.requests.length = s.tasks.fresh
  matchFiles : prepare (.file path) s.requests = some ((increasing s.tasks.fresh).map reply)

theorem initial (path : String) : Ready path {} := ⟨start,rfl,rfl⟩

theorem answered {x path id} (eq : Modules.Parse.ascii x = some path) :
    respond (.file path) ⟨id,.literal x,x,[]⟩ = some .namespaceObject := by
  change (guard (Modules.Parse.ascii x = some path) >>= fun _ =>
    some DynamicActive.Answer.namespaceObject) = _
  rw [guard,ite_eq_left eq]
  rfl

theorem extend {path reqs replies p i} (ok : prepare (.file path) reqs = some replies)
    (matches_ : valid path p = true) :
    prepare (.file path) (reqs ++ [⟨i,.literal p.path,p.path,[]⟩]) =
      some (replies ++ [reply i]) := by
  induction reqs generalizing replies with
  | nil =>
    cases ok
    rw [List.nil_append,prepare,answered (of_decide_eq_true matches_)]
    rfl
  | cons q qs ih =>
    rw [prepare] at ok
    obtain ⟨a,answer_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨as,rest,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases ok
    rw [List.cons_append,prepare,answer_,ih rest]
    rfl

theorem Ready.next {path s p} (h : Ready path s) (ok : valid path p = true) :
    Ready path (send s p) := by
  refine ⟨h.quiet.allocate,?_,?_⟩
  · change (s.requests ++ [_]).length = s.tasks.fresh + 1
    rw [List.length_append,h.size]
    rfl
  · change prepare (.file path) _ = some ((increasing (s.tasks.fresh+1)).map reply)
    rw [increasing,List.map_append]
    exact extend h.matchFiles ok

theorem Ready.after {path s} (h : Ready path s) {ps : List Probe}
    (ok : ps.all (valid path) = true) : Ready path (process s ps) := by
  induction ps generalizing s with
  | nil => exact h
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ih (h.next ok.1) ok.2

end JsProof.Test262.DynamicInvoke
