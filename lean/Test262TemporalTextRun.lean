import Test262TemporalTextCalls

/-!
Each callback reaches the successful ISO continuation, retaining the
input state and reading the real argument slots. Assertions are checked
against results determined before the expected literals are examined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalText
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

variable {S : Type} {r : Realm} {w t : World S} {p : Program} {e : Example}
  {i : ObjectId} {v : ISO.Reading} {base : Option ISO.Reading} {out : Answers}
variable {strict : Bool} {xs : List Example} {a n : Nat}

theorem Passed.continues (h : Passed p e v base out)
    (aligned : p.action.site.goal = ISO.target p.action.input) (r : Realm) (w : World S) :
    ∃ g state, p.action.site.goal = some g ∧ ISO.inspectFor g e.arg = .ok state ∧
      ∀ k, TemporalInvalid.convert r p.action.site e.arg w k = some (k g e.arg state w) := by
  obtain ⟨g,state,_,_,goal,ok,_⟩ := h.parsed.input
  have found := aligned.trans goal
  refine ⟨_,_,found,ok,?_⟩
  intro k
  simp only [TemporalInvalid.convert,found,ok]

structure Allowed (p : Program) : Prop where
  aligned : p.action.site.goal = ISO.target p.action.input
  uses : p.action.bound = p.binding.isSome
  call : callable p = true

structure Call (strict : Bool) (r : Realm) (p : Program) (i : ObjectId) (e : Example)
    (w m u t : World S) (v : ISO.Reading) (base : Option ISO.Reading) (out : Answers) : Prop where
  resolved : TemporalBuiltin.Resolved strict m.heap r.root r.fn p.action.site.target
  fn : r.calls r.fn = true
  entered : Entered r w e i p.action base m
  passed : Passed p e v base out
  converted : Converted strict r m v p.action base u
  returned : Returned r u out.first t
  second : ∀ other, out.second = some other → other = .comparison 0

theorem Passed.second {other} (proof : Passed p e v base out)
    (hit : out.second = some other) : other = .comparison 0 := by
  have answer := proof.answer
  cases act : p.action with
  | both f =>
    cases base with
    | none => rw [act] at answer; cases answer
    | some b =>
      rw [(proof.both act).2] at hit
      exact (Option.some.inj hit).symm
  | fromString f => rw [act] at answer; cases answer; cases hit
  | selfCompare f =>
    rw [act] at answer
    have eq := ISO.comparison_iff.mpr (show v.payload = v.payload ∧
      ISO.Result.comparison 0 = .comparison 0 from ⟨rfl,rfl⟩)
    simp only [Action.perform,eq] at answer
    cases answer; cases hit
  | localEquals n =>
    rw [act] at answer
    cases base <;> cases answer
    cases hit
  | member f op =>
    rw [act] at answer
    cases base with
    | none => cases answer
    | some b =>
      change (applyMember op b v).bind (fun x => some (Answers.mk x none)) = some out at answer
      cases found : applyMember op b v <;> rw [found] at answer <;> cases answer
      cases hit

theorem call (strict : Bool) (live : Live r p.action.site w) (s : Stored r w p i)
    (permit : Allowed p) (ok : trial p e = true) :
    ∃ m u t v base out, Call strict r p i e w m u t v base out ∧ w.extendsHeap t := by
  obtain ⟨v,base,out,proof⟩ := passed ok
  obtain ⟨m,entry,x⟩ := entered s live permit.uses permit.call proof.bound
  have pre := live.preserved x
  obtain ⟨u,steps,y⟩ := converted strict pre proof entry
  have valid := proof.valid
  rw [Answers.valid,Bool.and_eq_true] at valid
  obtain ⟨t,res,z⟩ := returned r u valid.1
  exact ⟨m,u,t,v,base,out,⟨pre.resolved strict,pre.callable,entry,proof,steps,res,
    fun _ => proof.second⟩,World.append x (World.append y z)⟩

inductive ForEach (strict : Bool) (r : Realm) (p : Program) (i a : ObjectId) :
    World S → Nat → List Example → World S → Prop where
  | done {start index} : ForEach strict r p i a start index [] start
  | step {start mid u t last index rest cell result b answers} {x : Example} :
      IntrinsicOwn.Reads start.heap a (Assign.indexKey index) cell →
      TemporalInvalid.Unpack start x.row cell →
      Call strict r p i x start mid u t result b answers →
      ForEach strict r p i a t (index+1) rest last →
      ForEach strict r p i a start index (x::rest) last

theorem visit (strict : Bool) (live : Live r p.action.site w) (s : Stored r w p i)
    (permit : Allowed p)
    (loaded : ∀ u, w.extendsHeap u → TemporalInvalid.Loaded u a n (xs.map Example.row))
    (rows : xs.all (trial p) = true) :
    ∃ t, ForEach strict r p i a w n xs t ∧ w.extendsHeap t := by
  induction xs generalizing w n with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at rows
    obtain ⟨m,u,t,result,b,out,one,kept⟩ := call strict live s permit rows.1
    have later : ∀ v, t.extendsHeap v → TemporalInvalid.Loaded v a (n+1) (xs.map Example.row) := by
      intro v pres
      cases loaded v (World.append kept pres) with
      | cons _ _ tail => exact tail
    obtain ⟨z,rest,pres⟩ := ih (live.preserved kept) (s.preserved kept) later rows.2
    cases loaded w (World.unchanged w) with
    | cons hit value _ => exact ⟨_,.step hit value one rest,World.append kept pres⟩

end JsProof.Test262.TemporalText
