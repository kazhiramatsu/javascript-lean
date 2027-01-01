import FlowTemporalMoveJoin

/-!
Complete staged calendar scripts. The VM declaration sequence and
the paired concrete execution are required in every admitted realm.
The example realm forces a real, tested execution. No unverified
calendar data is introduced by the split into source chunks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMoveComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Expected Calendars)
open TemporalBoundary (Host Live Start)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove TemporalPlans
open Flow (Runs)


variable {S : Type} {r : Host} {c : TemporalMove.Context} {strict : Bool}
  {sys : Machine TemporalMove.Store} {st mid last : TemporalMove.Store}
  {xs ys : List TemporalMove.Statement} {head : TemporalMove.Statement}
  {x : Start} {amt : Amount} {call : TemporalMove.Call} {out : Answer} {m : Mode}
  {v : DateValue} {src first second : Key} {k : Key} {exp : Expected}
variable {pendingRows : List TemporalMove.Statement} {e f : Env}
  {w t : World S} {a b : Calendars} {target : Object}

def Realizes (strict : Bool) (c : TemporalMove.Context) (xs : List TemporalMove.Statement)
    (r : Host) (w : World S) (a : Calendars) (target : Object) : Prop :=
  ∃ e final, Trace (prepare strict xs) ⟨target,[]⟩ () e ∧
    Linked strict r c ⟨{},e,w,a⟩ xs [] final ∧ final.store.tested = true

theorem sound (ran : Realizes strict c xs r w a target) :
    Realized strict c xs r w a target := by
  obtain ⟨e,final,pre,link,tested⟩ := ran
  exact ⟨e,final.env,final.world,final.calendars,final.store,prepare_iff.mp pre,
    concrete link,retained link,(terminal link).represented,tested,executes_iff.mp (machine link)⟩

theorem complete (strict : Bool) (ok : verify c xs = true) (live : Live r c.p w)
    (allowed : Allowed xs target) (a : Calendars) : Realizes strict c xs r w a target := by
  obtain ⟨sep,last,ran,tested⟩ := verify_iff.mp ok
  obtain ⟨e,decl,sc⟩ := setup strict target sep allowed
  have ready : Ready r c ⟨{},e,w,a⟩ (xs ++ []) := by
    rw [List.append_nil]
    exact ⟨⟨live,by intro k item hit; cases hit⟩,sc⟩
  obtain ⟨final,link,eq⟩ := lift strict ready ran
  exact ⟨e,final,prepare_iff.mpr decl,link,eq.symm ▸ tested⟩

theorem real_iff (live : Live r c.p w) (allowed : Allowed xs target) :
    Realizes strict c xs r w a target ↔ Realized strict c xs r w a target :=
  ⟨sound,fun ok => complete strict (real_accepted ok) live allowed a⟩

def File (strict : Bool) (c : TemporalMove.Context) (xs : List TemporalMove.Statement) : Prop :=
  ∀ (S : Type) (r : Host) (w : World S) (a : Calendars) (target : Object),
    Live r c.p w → Allowed xs target → Realizes strict c xs r w a target

theorem realized (ok : File strict c xs) :
    Realizes strict c xs TemporalBoundary.Example.realm
      (TemporalBoundary.Example.world c.p) (fun _ => none) {} :=
  ok _ _ _ _ _ (TemporalBoundary.Example.live _) (fun _ => ⟨rfl,rfl⟩)

theorem check_iff : verify c xs = true ↔ File strict c xs :=
  ⟨fun ok _ _ _ a _ pre allowed => complete strict ok pre allowed a,
    fun ok => real_accepted (sound (realized ok))⟩

theorem file_iff : File strict c xs ↔ Verified strict c xs :=
  check_iff.symm.trans verified_iff.symm

theorem certificate {body : String} (cert : Staged.Certificate body) (strict : Bool) :
    File strict cert.ctx cert.tree.items := check_iff.mp cert.accepted

def Pass (mode : Bool) (effective : String) : Prop :=
  ∃ header body c items, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells (read c) true items body ∧ File mode c items

theorem pass_iff {effective : String} :
    Pass strict effective ↔ Staged.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} (cert : Staged.Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,_,_,congrArg (script strict) bind,comment,cert.tree.source,certificate cert strict⟩

end JsProof.Test262.TemporalMoveComposition
