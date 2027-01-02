import JModelForInOrderSetup

/-!
Read the produced setup heap before selecting the loop bound. The
body can add a key during traversal. Expected keys participate in the
terminal comparison only, never in the next-key operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInOrderFile
open Test262 Test262.ForInOrder
open GeneratorMeta (Store)
open Flow.Linear (Code effect store)
open Objects.ForIn (start budget)
open AsyncMachine (Ends)
open ForInOrderSetup

def body (p : ForInOrder.Plan) : Flow.ForInLoop.Actions Unit :=
  match p.late with
  | none => fun _ => .done ()
  | some (atKey,k,v) => fun key =>
    if key = atKey then one (.put k v) else .done ()

theorem acts (p : ForInOrder.Plan) : Flow.ForInLoop.Models (body p) (act p) := by
  intro key h
  unfold body act
  cases p.late with
  | none => rfl
  | some x =>
    obtain ⟨a,k,v⟩ := x
    dsimp only
    by_cases cond : key = a
    · rw [ite_eq_left cond,ite_eq_left cond]
      exact changed (.put k v) _
    · rw [ite_eq_right cond,ite_eq_right cond]; rfl

def enumerate (p : ForInOrder.Plan) : Code Store (List Values.Text) :=
  .read fun h => Flow.ForInLoop.walk (body p) (budget h) (Objects.ForIn.start 0)

theorem keys {p : ForInOrder.Plan} {h t : Store} {ks : List Values.Text} :
    Ends (enumerate p) h ks t ↔
      Objects.ForIn.run (act p) (budget h) h (Objects.ForIn.start 0) = some (ks,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,enumerate,effect,
    Flow.ForInLoop.walk_effect (acts p)]

def trial (p : ForInOrder.Plan) : Code Store (List Values.Text) :=
  (prepare p.changes).bind fun _ => enumerate p

def Observed (q : ForInOrder.Trial) : Prop :=
  ∃ t, Ends (trial q.plan) (initial q.plan) q.expected t

theorem observed_iff {q : ForInOrder.Trial} : Observed q ↔ q.Executed := by
  constructor
  · rintro ⟨t,done⟩
    obtain ⟨h,a,b⟩ := ImmutableMachine.next.mp done
    exact ⟨h,t,prepared.mp a,keys.mp b⟩
  · rintro ⟨h,t,a,b⟩
    exact ⟨t,ImmutableMachine.next.mpr ⟨h,prepared.mpr a,keys.mpr b⟩⟩

theorem stable {q : ForInOrder.Trial} (done : Observed q) (steady : q.plan.late = none) :
    q.expected.Nodup ∧ ∃ h, Ends (prepare q.plan.changes) (initial q.plan) () h ∧
      Ends (enumerate q.plan) h q.expected h ∧
      ∀ k, Properties.Enumerates h 0 k ↔ ∃ name ∈ q.expected, k = .string name := by
  obtain ⟨nd,h,t,built,walk,finish⟩ := (observed_iff.mp done).history
  obtain ⟨rfl,flags⟩ := finish steady
  obtain ⟨u,v,setup,order⟩ := observed_iff.mp done
  have eq := built.computes.symm.trans setup.computes
  cases Option.some.inj eq
  have last := walk.deterministic (Objects.ForIn.sound order)
  exact ⟨nd,_,prepared.mpr built,keys.mpr (last.2.symm ▸ order),flags⟩

def Evidence (p : ForInOrder.Program) := ∀ q ∈ p.all, Observed q

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    ForInOrder.Pass strict src ↔
      Accepted sys s AsyncFromSync.lexAll ForInOrder.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,fun q m => observed_iff.mpr (d q m)⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,fun q m => observed_iff.mp (d q m)⟩⟩

end JsProof.JSCert.Registered.ForInOrderFile
