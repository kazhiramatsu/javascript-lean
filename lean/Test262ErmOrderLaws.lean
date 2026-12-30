import Test262ErmOrderRun

/-!
Where the outer assertion runs distinguishes waiting twice from returning immediately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmOrder
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)

theorem compared_at {p env tasks m n} (exec : Trace p env tasks m n)
    (has : Task.complete 0 ∈ tasks) :
    ∃ s f, timing p.action s = true ∧
      ResourceEffect.compare ⟨env,s.world⟩ false "disposed" p.expectedLog = some f := by
  induction exec with
  | nil => cases has
  | cons here _ ih =>
    cases has with
    | tail _ later => exact ih later
    | head =>
      cases here with
      | head _ _ run =>
        obtain ⟨_,check,_⟩ := Assign.bind_some_iff.mp run
        obtain ⟨_,whenOk,f,array,_⟩ := verifiedLog check
        exact ⟨_,f,whenOk,array⟩

theorem client (a : Action) : Task.complete 0 ∈ a.schedule := by
  cases a with
  | twice moved _ _ _ =>
    cases moved with
    | false => exact .tail _ (.head _)
    | true => exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | around _ _ _ _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | one _ => exact .tail _ (.tail _ (.head _))

def Compared (p : Program) (s : State) : Prop :=
  ∃ env f, ResourceEffect.compare ⟨env,s.world⟩ false "disposed" p.expectedLog = some f

theorem comparison {p} (ok : Runs p) : ∃ s, Compared p s ∧ timing p.action s = true := by
  obtain ⟨_,_,_,_,_,_,_,_,exec,_⟩ := ok
  obtain ⟨s,f,whenOk,array⟩ := compared_at exec (client _)
  exact ⟨s,⟨_,f,array⟩,whenOk⟩

theorem overlapping {flag x y expected} (ok : Runs ⟨.twice false flag x y,expected⟩) :
    ∃ s, Compared ⟨.twice false flag x y,expected⟩ s ∧
      s.jobs.lookup 2 = some (.pending []) := by
  obtain ⟨s,cmp,hit⟩ := comparison ok
  refine ⟨s,cmp,?_⟩
  unfold timing at hit
  cases state : s.jobs.lookup 2 with
  | none => rw [state] at hit; cases hit
  | some a =>
    rw [state] at hit
    cases a with
    | pending ks => cases ks with
      | nil => rfl
      | cons => cases hit
    | settled => cases hit

theorem waited {flag x y expected} (ok : Runs ⟨.twice true flag x y,expected⟩) :
    ∃ s, Compared ⟨.twice true flag x y,expected⟩ s ∧
      s.jobs.lookup 2 = some (.settled success) := by
  obtain ⟨s,cmp,hit⟩ := comparison ok
  refine ⟨s,cmp,?_⟩
  unfold timing at hit
  cases state : s.jobs.lookup 2 with
  | none => rw [state] at hit; cases hit
  | some a =>
    rw [state] at hit
    cases a with
    | pending => cases hit
    | settled r =>
      have eq := of_decide_eq_true (show decide (r = success) = true from hit)
      rw [eq]

theorem compare_index {p s} (ok : Compared p s) :
    ∃ env i o vs, ResourceEffect.ref env s.world "disposed" = some i ∧ s.world.node i = some o ∧
      ResourceEffect.Computed ⟨env,s.world⟩ p.expectedLog vs ∧
      Arrays.lengthOf o = some (vs.length,true) ∧
      ∀ j v, ResourceEffect.Log.element vs j = some v →
        o.own (Assign.indexKey j) = some (.fresh v) := by
  obtain ⟨env,f,cmp⟩ := ok
  obtain ⟨i,vs,o,_,_,owner,node,_,_,_,_,vals,_,_,len,all⟩ := ResourceEffect.compared cmp
  exact ⟨env,i,o,vs,owner,node,ResourceEffect.computed vals,len,all⟩

end JsProof.Test262.ErmOrder
