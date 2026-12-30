import Test262SmInnerCallerAccess

/-!
Two awaited-free AsyncFunctionStart calls complete synchronously inside the caller. Their results and the host rejection tracker remain observable after both calls, independently of any older jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmInnerCaller
open Objects
open CallerPolicy (Policy Answer Frame Stack Kind localStrict)
open FunctionAccess (property poison receiver Log Store)
open GeneratorMeta (V)

abbrev Tasks := Async.State Unit

-- A successful return from g reaches the harness assertion. An abrupt
-- property access exits the async body before the assertion. Abrupt
-- outcomes use disjoint tags and distinct identities at the two sites.
inductive Exit where
  | implicit | accessError | harnessError
  deriving DecidableEq, Repr

def check (x : V) := Properties.same x (.primitive .null)

def exitOf (ref : Nat) (a : Answer) : Exit :=
  match result ref a with
  | .normal x => if check x then .implicit else .harnessError
  | .typeError => .accessError
  | .throwValue _ => .harnessError

def trace (ref : Nat) (a : Answer) : List (V × Bool) :=
  match result ref a with
  | .normal x => [(x,check x)]
  | _ => []

theorem outcomes (ref : Nat) :
    exitOf ref .exception = .accessError ∧ trace ref .exception = [] ∧
    exitOf ref .disclosed = .harnessError ∧ trace ref .disclosed = [(.object ref,false)] ∧
    exitOf ref .hidden = .implicit ∧ trace ref .hidden = [(.primitive .null,true)] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def Exit.answer (i : Nat) : Exit → Async.Outcome
  | .implicit => .fulfilled (.scalar .undef)
  | .accessError => .rejected (.object (11+i))
  | .harnessError => .rejected (.testError (11+i))

def Exit.tracked (i : Nat) : Exit → List Nat
  | .implicit => []
  | _ => [i]

theorem supported (e : Exit) (i : Nat) : (e.answer i).supported = true := by
  cases e <;> rfl

def updated (s : Tasks) (e : Exit) :=
  s.alloc.notify s.fresh [] (e.answer s.fresh)

structure Settlement (s t : Tasks) (e : Exit) : Prop where
  created : s.alloc.lookup s.fresh = some (.pending [])
  complete : s.alloc.settle s.fresh (e.answer s.fresh) = some t
  settled : t.lookup s.fresh = some (.settled (e.answer s.fresh))
  retained : ∀ i, i < s.fresh → t.lookup i = s.lookup i
  fresh : t.fresh = s.fresh + 1
  queue : t.queue = s.queue
  unhandled : t.unhandled = e.tracked s.fresh ++ s.unhandled

theorem settlement (s : Tasks) (e : Exit) : Settlement s (updated s e) e := by
  refine ⟨s.allocated,Async.State.settle_pending s.allocated _ (supported ..),
    s.alloc.put_here _ _,?_,rfl,?_,?_⟩
  · intro i lt
    exact (s.alloc.notify_preserves _ _ _ _ (Nat.ne_of_gt lt)).trans (s.alloc_preserves _ lt)
  · exact List.append_nil _
  · cases e <;> rfl

theorem once {s t : Tasks} {e : Exit} (run : Settlement s t e) (later : Async.Outcome) :
    t.settle s.fresh later = some t :=
  Async.State.settle_ignored run.settled later

def final (s : Tasks) (a b : Exit) := updated (updated s a) b

-- unhandled is a stack in Async.State. The host sees the two tracker
-- calls in chronological order. A rejection does not stop the Script.
structure Both (s t : Tasks) (a b : Exit) : Prop where
  first : Settlement s (updated s a) a
  second : Settlement (updated s a) t b
  left : t.lookup s.fresh = some (.settled (a.answer s.fresh))
  right : t.lookup (s.fresh+1) = some (.settled (b.answer (s.fresh+1)))
  existing : ∀ i, i < s.fresh → t.lookup i = s.lookup i
  serial : t.fresh = s.fresh + 2
  ready : t.queue = s.queue
  tracked : t.unhandled = b.tracked (s.fresh+1) ++ (a.tracked s.fresh ++ s.unhandled)

theorem both (s : Tasks) (a b : Exit) : Both s (final s a b) a b := by
  have h := settlement s a
  have k := settlement (updated s a) b
  refine ⟨h,k,(k.retained _ (Nat.lt_succ_self _)).trans h.settled,k.settled,?_,
    rfl,k.queue.trans h.queue,?_⟩
  · intro i lt
    exact (k.retained _ (Nat.lt_succ_of_lt lt)).trans (h.retained i lt)
  · change (updated (updated s a) b).unhandled = _
    rw [k.unhandled,h.unhandled,h.fresh]

end JsProof.Test262.SmInnerCaller
