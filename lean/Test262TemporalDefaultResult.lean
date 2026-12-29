import Test262TemporalDefaultPrepare

/-!
Execute one statement and each of its comparisons. The selected
overflow policy comes from taking the optional argument and reading
its fields. Nothing in the policy lookup calls a method of the
options object. The output retains the original realm's prototype.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

variable {S : Type} {w t : World S} {r : Realm} {i j : ObjectId}
  {s : Source} {row : Row} {v : Payload}

def correct (s : Source) (row : Row) : Bool :=
  match compute row.localFields s with
  | none => false
  | some value => !row.comparisons.isEmpty && row.comparisons.all (agrees value)

structure Accepted (s : Source) (row : Row) (v : Payload) : Prop where
  result : compute row.localFields s = some v
  computed : Computed v row.localFields s
  observed : (!row.comparisons.isEmpty) = true
  matched : ∀ e ∈ row.comparisons, Matches v e

theorem accepted_row (h : correct s row = true) : ∃ v, Accepted s row v := by
  unfold correct at h
  split at h
  · cases h
  · rename_i v eq
    rw [Bool.and_eq_true] at h
    exact ⟨v,eq,computed eq,h.1,verified_all h.2⟩

theorem Accepted.unique {other} (a : Accepted s row v) (b : Accepted s row other) : v = other :=
  Option.some.inj (a.result.symm.trans b.result)

def Policy (s : Source) (f : Form) : Prop :=
  Options.parameter .optional f.value = .normal f.resolve ∧
  ∀ call, observe f call (keys s.zoned) =
    some ((keys s.zoned).map (fun _ => Objects.Value.undef)) ∧
    (observe f call [.overflow]).bind (fun xs => xs.head?.bind overflow) =
    some (Options.ascii "constrain")

theorem policy (s : Source) (f : Form) : Policy s f :=
  ⟨accepted f,fun call => ⟨observed f call _,defaults f call⟩⟩

structure Run (strict : Bool) (r : Realm) (s : Source) (w : World S) (i j : ObjectId)
    (row : Row) (k : ObjectId) (z : World S) (v : Payload) (n : ObjectId) (t : World S) : Prop where
  callee : TemporalBuiltin.Resolved strict w.heap r.root r.fn s.site.target
  receiver : Resolved r s w i
  argument : Prepared r w i j s row.localFields k z
  settings : Policy s row.form
  evaluation : Accepted s row v
  created : z.create r.prototype v = some (n,t)
  fresh : z.Created r.prototype v n t
  readback : t.internal n = some v
  branded : Ready r t s.site.family n

theorem run (strict : Bool) (env : Env r s w i j) (ok : correct s row = true) :
    ∃ k z v n t, Run strict r s w i j row k z v n t ∧ w.extendsHeap t := by
  obtain ⟨v,accepted⟩ := accepted_row ok
  obtain ⟨k,z,prep,wz⟩ := prepared env accepted.computed
  have valid := accepted.computed.valid
  obtain ⟨n,t,made,state⟩ := World.created z r.prototype valid.2
  have data := state.2.2.2.1
  have node := state.2.2.1
  rw [valid.1] at node
  exact ⟨k,z,v,n,t,⟨env.live.resolved strict,env.resolved,prep,policy _ _,accepted,
    made,state,data,⟨v,data,valid.1,valid.2,node⟩⟩,
    World.append wz state.2.2.2.2.2.2⟩

end JsProof.Test262.TemporalDefault
