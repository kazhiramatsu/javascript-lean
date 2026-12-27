import Test262DynamicInvokeQueue
import Test262DynamicOptionPair

/-!
Two EvaluateImportCall executions. The freshness proof works for arbitrary paths and arbitrary initial promise state. Matching names in a single supplied graph still allocate two distinct promises. The generic pending-state projection is the same before observers register.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicReuse
open DynamicActive (Batch Tasks Request submit capability prepare)
open Values (Text)
open DynamicOption.Load.Pair (Engine)

structure Paths where
  left : Text
  right : Text
  deriving Repr

def Paths.matchName (p : Paths) (path : String) : Bool :=
  decide (Modules.Parse.ascii p.left = some path) &&
  decide (Modules.Parse.ascii p.right = some path)

def ordinary : DynamicSyntax.Tail := ⟨false,false⟩

def issue (p : Paths) (s : Batch) : Option (Nat × Nat × Batch) := do
  let (i,s) ← capability (.literal p.left) ordinary s
  let (j,s) ← capability (.literal p.right) ordinary s
  return (i,j,s)

def last (p : Paths) (s : Batch) : Batch :=
  (submit (.literal p.right) (submit (.literal p.left) s).2).2

theorem fresh (p : Paths) (s : Batch) :
    issue p s = some (s.tasks.fresh,s.tasks.fresh+1,last p s) ∧
    Async.Value.same (.promise s.tasks.fresh) (.promise (s.tasks.fresh+1)) = false ∧
    (last p s).tasks.lookup s.tasks.fresh = some (.pending []) ∧
    (last p s).tasks.lookup (s.tasks.fresh+1) = some (.pending []) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold issue
    rw [DynamicActive.dispatched,Option.bind_eq_bind,Option.bind_some]
    rfl
  · change decide (Async.Value.promise s.tasks.fresh = .promise (s.tasks.fresh+1)) = false
    exact decide_eq_false (fun eq => Nat.ne_of_lt (Nat.lt_succ_self _) (Async.Value.promise.inj eq))
  · change s.tasks.alloc.alloc.lookup s.tasks.fresh = _
    rw [s.tasks.alloc.alloc_preserves _ (Nat.lt_succ_self _)]
    exact s.tasks.allocated
  · exact s.tasks.alloc.allocated

-- The same two pending ids initialize the generic state for the
-- no-observer Script and the one with Promise.all reaction tags.
def blank (α : Type) := ({} : Async.State α).alloc.alloc

def subscribe : Option Engine := do
  let e ← (blank DynamicOption.Load.Pair.Reaction).alloc.alloc.subscribe 0 (.collect false)
  let e ← e.alloc.subscribe 1 (.collect true)
  let e ← e.alloc.subscribe 2 .consume
  e.alloc.subscribe 5 .notify

theorem registration (p : Paths) :
    (last p {}).tasks = blank Unit ∧ subscribe = DynamicOption.Load.Pair.begin := ⟨rfl,rfl⟩

structure Issued (path : String) (p : Paths) : Prop where
  first : Modules.Parse.ascii p.left = some path
  next : Modules.Parse.ascii p.right = some path
  calls : issue p {} = some (0,1,last p {})
  distinct : Async.Value.same (.promise 0) (.promise 1) = false
  pending : (last p {}).tasks = blank Unit
  replies : prepare (.file path) (last p {}).requests =
    some [DynamicInvoke.reply 0,DynamicInvoke.reply 1]

theorem issued {path p} (matched : Paths.matchName p path = true) : Issued path p := by
  rw [Paths.matchName,Bool.and_eq_true] at matched
  have left := of_decide_eq_true matched.1
  have right := of_decide_eq_true matched.2
  refine ⟨left,right,(fresh p {}).1,(fresh p {}).2.1,(registration p).1,?_⟩
  change prepare (.file path)
    [⟨0,.literal p.left,p.left,[]⟩,⟨1,.literal p.right,p.right,[]⟩] = _
  rw [prepare,DynamicActive.okName left,prepare]
  have reply : DynamicActive.respond (.file path) ⟨1,.literal p.right,p.right,[]⟩ =
      some .namespaceObject := by
    change (guard (Modules.Parse.ascii p.right = some path) >>= fun _ =>
      some DynamicActive.Answer.namespaceObject) = _
    rw [guard,ite_eq_left right]; rfl
  rw [reply]; rfl

end JsProof.Test262.DynamicReuse
