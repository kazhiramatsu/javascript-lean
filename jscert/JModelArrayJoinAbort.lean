import JModelArrayJoinMethod

/-! A join exception either comes from preparation or follows a
complete prefix of converted items. Resolve a failed read further
into the indexed getter or conversion of its returned value. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayJoinVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next chain)
open Test262.JoinScripts (Realm V Printer Render Method)
open Test262.JoinScripts.JoinFlow (Code ResultCode)
open Values (Text)
variable {h t u : Realm} {i : ObjectId}

open Flow.JoinSchedule (read read_iff prepare prepare_iff element element_iff)
open Test262.JoinScripts (algorithm asValue budget)

def Failure (self separator : V) (h : Realm)
    (out : Objects.Completion Text) (t : Realm) (work : Nat) : Prop :=
  (work = 0 ∧ ∃ bad, Runs machine (prepare (schedule converter) self separator) h bad t ∧
    ArrayJoin.SameFailure (bad,t) (out,t)) ∨
  ∃ p start current units,
    Runs machine (prepare (schedule converter) self separator) h (.normal p) start ∧
    Pieces p.source start 0 units current ∧ units.length < p.length ∧
    work = units.length + 1 ∧
    Runs machine (read (schedule converter) p.source units.length) current out t

theorem abrupt {self separator out work} (bad : ArrayJoin.Abrupt (out,t))
    (ran : ArrayJoin.Executes algorithm h self separator (out,t) work) :
    Failure self separator h out t work := by
  have model := scheduled converter_ok
  rcases ran.abrupt bad with ⟨rfl,err,first,same⟩ | ⟨p,start,current,units,pre,parts,short,cost,last⟩
  · cases same with
    | typeError => exact .inl ⟨rfl,_,(prepare_iff model _ _).mpr first,.typeError⟩
    | thrown => exact .inl ⟨rfl,_,(prepare_iff model _ _).mpr first,.thrown⟩
  · exact .inr ⟨p,start,current,units,(prepare_iff model _ _).mpr pre,pieces_iff.mpr parts,
      short,cost,(read_iff model _ _).mpr last⟩

theorem interrupted {self args out}
    (ran : Runs machine (builtin self args .join) h out t)
    (notNormal : ∀ v, out ≠ .normal v) :
    ∃ work failure, work ≤ budget ∧ Outcome.map asValue (failure,t) = (out,t) ∧
      Failure self (args.head?.getD .undef) h failure t work := by
  obtain ⟨⟨failure,u⟩,work,steps,small,eq⟩ := builtin_iff.mp ran
  cases failure with
  | normal s => cases eq;exact False.elim (notNormal _ rfl)
  | typeError | throwValue =>
    cases eq
    exact ⟨work,_,small,rfl,abrupt True.intro steps⟩

theorem failed_read {k out}
    (readAt : Runs machine (read (schedule converter) i k) h out t) :
    (∃ v u, Runs machine ((schedule converter).base.get i (Assign.indexKey k)) h (.normal v) u ∧
      Runs machine (element (schedule converter) v) u out t) ∨
    (ArrayJoin.Abrupt (out,t) ∧ Runs machine ((schedule converter).base.get i (Assign.indexKey k))
      h (Objects.Completion.map (fun _ => Objects.Value.undef) out) t) := by
  have model := scheduled converter_ok
  rcases ArrayJoin.failure_source ((read_iff model _ _).mp readAt)
    with ⟨v,u,get,converted⟩ | ⟨bad,failed⟩
  · exact .inl ⟨v,u,(model.base.get _ _).mpr get,(element_iff model _).mpr converted⟩
  · exact .inr ⟨bad,(model.base.get _ _).mpr failed⟩

end JsProof.JSCert.Registered.ArrayJoinVM
