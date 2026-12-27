import Test262ModuleAwaitKeysRead
import Test262ModuleAwaitKeysJobs

/-!
Interleave the reactions with the heap steps. Each resumption supplies
the Number used by ToPropertyKey. Lookup of the base reference happens
before the suspension. The closed driver has no intervening heap writes.
Only a reached, disagreeing final SameValue may return some false.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.ModuleAwaitKeys
open Values Objects Classes.WithComputed
open ModuleAwait (Clock)

def named (s : Stage) (i : Item) (n : Nat) (next : Stage) : Prop :=
  i.key = .atom (.literal (.natural n)) ∧
  (∀ g, i.key.eval g = some (.natural n,g)) ∧
  ∃ key, keyOf (.natural n) = some key ∧ s.step i = some next

theorem literal_key {e n} (h : amount e = some n) :
    e = .atom (.literal (.natural n)) := by
  cases e with
  | atom op =>
    cases op with
    | literal v => cases v <;> first | contradiction | cases h; rfl
    | _ => contradiction
  | _ => contradiction

theorem named_key {s i n next} (num : itemAmount i = some n)
    (step : Stage.step s i = some next) : named s i n next := by
  have eq := literal_key num
  obtain ⟨v,key,ev,ok⟩ := step_key step
  rw [eq] at ev
  change some (Prim.natural n,s.global) = some (v,next.global) at ev
  have same := congrArg Prod.fst (Option.some.inj ev)
  change Prim.natural n = v at same
  subst v
  exact ⟨eq,fun g => by rw [eq]; rfl,key,ok,step⟩

def Accessed (s : State) (a : Assertion) (n : Nat) (v : Datum) (next : State) : Prop :=
  a.before = none ∧ next.global = s.global ∧
  ∃ base viaString op receiver key,
    a.actual = .access base (.atom (.literal (.natural n))) viaString op ∧
    Receiver.resolve s.heap base = some receiver ∧
    referenceKey (.natural n) viaString = some key ∧ keyOf (.natural n) = some key ∧
    applyAccess s.heap receiver key op = some (.normal (.primitive v),next.heap)

theorem accessed {s a n v next} (num : indexed a = some n)
    (seen : sample s a = some (v,next)) : Accessed s a n v next := by
  have shape : a.before = none ∧ ∃ base e viaString op,
      a.actual = .access base e viaString op ∧ amount e = some n := by
    unfold indexed at num
    cases empty : a.before with
    | some => rw [empty] at num; contradiction
    | none =>
      rw [empty] at num
      cases form : a.actual with
      | binding => rw [form] at num; contradiction
      | access base e viaString op =>
        rw [form] at num
        exact ⟨rfl,base,e,viaString,op,rfl,num⟩
  obtain ⟨empty,base,e,viaString,op,form,literal⟩ := shape
  · have eq := literal_key literal
    subst e
    rw [sample,empty,form] at seen
    change observe s (.access base (.atom (.literal (.natural n))) viaString op) = _ at seen
    rw [observe] at seen
    obtain ⟨receiver,found,seen⟩ := Assign.bind_some_iff.mp seen
    change (referenceKey (.natural n) viaString >>= fun key => do
      let (.normal (.primitive actual),after) ← applyAccess s.heap receiver key op | none
      return (actual,State.mk s.global after)) = some (v,next) at seen
    obtain ⟨key,ok,seen⟩ := Assign.bind_some_iff.mp seen
    obtain ⟨⟨r,heap⟩,applied,seen⟩ := Assign.bind_some_iff.mp seen
    cases r with
    | normal x =>
      cases x with
      | primitive value =>
        cases seen
        exact ⟨empty,rfl,base,viaString,op,receiver,key,form,found,ok,
          (explicit_string _ _).symm.trans ok,applied⟩
      | _ => contradiction
    | _ => contradiction

def judge (s : State) : List Assertion → Option Bool
  | [] => some true
  | a :: rest => do
    let (v,next) ← sample s a
    if Harness.same v a.expected.datum then judge next rest
    else if rest.isEmpty then some false else none

theorem passed {s tests} (ok : judge s tests = some true) :
    ∃ final, Completes s tests final := by
  induction tests generalizing s with
  | nil => exact ⟨_,.done⟩
  | cons a rest ih =>
    rw [judge] at ok
    obtain ⟨⟨v,next⟩,seen,ok⟩ := Assign.bind_some_iff.mp ok
    change (if Harness.same v a.expected.datum then judge next rest
      else if rest.isEmpty then some false else none) = _ at ok
    split at ok
    next same =>
      obtain ⟨final,h⟩ := ih ok
      exact ⟨final,.step seen (.sameValue same) h⟩
    next => split at ok <;> contradiction

inductive Phase where
  | naming (stage : Stage) (remaining : List Item)
  | testing (state : State) (remaining : List Assertion)

inductive Driver (subject : Subject) (checks : List Assertion) :
    Clock → Phase → Clock → State → Bool → Prop where
  | done : Driver subject checks c (.testing s []) c s true
  | naming : Awaited c n mid → named stage i n next →
      Driver subject checks mid (.naming next tail) after final verdict →
      Driver subject checks c (.naming stage (i::tail)) after final verdict
  | built {s : State} : Stage.finish stage subject = some s.heap → s.global = stage.global →
      Driver subject checks c (.testing s checks) after final verdict →
      Driver subject checks c (.naming stage []) after final verdict
  | testing : Awaited c n mid → Accessed s a n v next →
      Harness.Returns (some true) v a.expected.datum →
      Driver subject checks mid (.testing next rest) after final verdict →
      Driver subject checks c (.testing s (a::rest)) after final verdict
  | mismatch : Awaited c n after → Accessed s a n v next → v ≠ a.expected.datum →
      Driver subject checks c (.testing s [a]) after next false

theorem afterBuild {subject checks c after tests s ns verdict}
    (ok : judge s tests = some verdict) (keys : project indexed tests = some ns)
    (jobs : Suspensions c ns after) :
    ∃ final, Driver subject checks c (.testing s tests) after final verdict := by
  induction tests generalizing s c ns with
  | nil =>
    cases keys
    cases jobs
    cases ok
    exact ⟨_,.done⟩
  | cons a rest ih =>
    rw [project] at keys
    obtain ⟨n,num,keys⟩ := Assign.bind_some_iff.mp keys
    obtain ⟨tail,more,keys⟩ := Assign.bind_some_iff.mp keys
    cases keys
    cases jobs with
    | next step jobs =>
      rw [judge] at ok
      obtain ⟨⟨v,next⟩,seen,ok⟩ := Assign.bind_some_iff.mp ok
      have access := accessed num seen
      change (if Harness.same v a.expected.datum then judge next rest
        else if rest.isEmpty then some false else none) = _ at ok
      split at ok
      next same =>
        obtain ⟨final,run⟩ := ih ok more jobs
        exact ⟨_,.testing step access (.sameValue same) run⟩
      next failed =>
        cases rest with
        | cons => contradiction
        | nil =>
          cases ok
          cases more
          cases jobs
          exact ⟨_,.mismatch step access (fun eq => failed ((Harness.same_iff _ _).mpr eq))⟩

theorem duringBuild {subject stage items ready} {s : State} {tests verdict c after keys refs}
    (ok : collect stage items = some ready)
    (finish : ready.finish subject = some s.heap) (global : s.global = ready.global)
    (assertions : judge s tests = some verdict)
    (names : project itemAmount items = some keys) (indexes : project indexed tests = some refs)
    (jobs : Suspensions c (keys ++ refs) after) :
    ∃ final, Driver subject tests c (.naming stage items) after final verdict := by
  induction items generalizing stage c keys with
  | nil =>
    cases ok
    cases names
    obtain ⟨final,done⟩ := afterBuild (subject := subject) (checks := tests) assertions indexes jobs
    exact ⟨final,.built finish global done⟩
  | cons i rest ih =>
    rw [project] at names
    obtain ⟨n,num,names⟩ := Assign.bind_some_iff.mp names
    obtain ⟨tail,more,names⟩ := Assign.bind_some_iff.mp names
    cases names
    rw [collect] at ok
    obtain ⟨next,step,ok⟩ := Assign.bind_some_iff.mp ok
    rw [List.cons_append] at jobs
    cases jobs with
    | next dispatch jobs =>
      obtain ⟨final,run⟩ := ih ok more jobs
      exact ⟨final,.naming dispatch (named_key num step) run⟩

end JsProof.Test262.ModuleAwaitKeys
