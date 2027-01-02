import FlowAnnexRealmBlock
import Test262AnnexLocalRun

/-!
A Script publishes a nonconfigurable function and records the var name.
The next Script fails the var-binding preflight before installing x.
That SyntaxError is delivered to the first assertion and the later
read returns ReferenceError to the second assertion in the same realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
namespace JsProof.Test262.AnnexLocalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open GeneratorMeta (num key str ascii)
open LexicalInit (Store reserve initialized)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict flag selection : Bool} {a b n i : Nat}


open AnnexLocal (Record Rejection lasting secondScript)
open AnnexRealm (initial name)
open Values (Text)

def fresh : Record := ⟨initial.visible,[]⟩

def objectPart : Projection Object Record :=
  projection Record.object (fun s g => {s with object := g})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def publish : Code Record Unit :=
  (objectPart.lift id (AnnexRealmComposition.install true false)).bind fun _ =>
    modify fun g => {g with vars := name :: g.vars}

theorem publish_eq : store publish fresh = AnnexLocal.publish := by
  rw [publish,store_then,AnnexEvalComposition.lift_store,AnnexRealmComposition.install_eq]
  rfl

def preflight : Code Record Rejection :=
  .read fun s =>
    if name ∈ s.vars then .done .syntax
    else .read fun t =>
      if AnnexRealm.restricted t.object then .done .syntax
      else .blocked "no lexical conflict"

theorem preflight_eq (s : Record) :
    effect preflight s = (do let (some e,t) ← AnnexLocal.nextScript s | none
                             pure (e,t)) := by
  rw [preflight,effect,AnnexLocal.nextScript]
  by_cases h : name ∈ s.vars
  · rw [ite_eq_left h,ite_eq_left h];rfl
  · rw [ite_eq_right h,ite_eq_right h,effect]
    cases AnnexRealm.restricted s.object <;> rfl

def missing : Code Record Rejection :=
  .read fun s => match s.object.own (key "x") with
  | some _ => .blocked "x was installed"
  | none => fetch (GeneratorMeta.intrinsicHeap.node GeneratorMeta.objectProto) fun proto =>
    match proto.own (key "x") with
    | some _ => .blocked "x was inherited"
    | none => .done .reference

theorem missing_eq (s : Record) : effect missing s =
    (AnnexLocal.unresolved s).map fun err => (err,s) := by
  rw [missing,effect,AnnexLocal.unresolved]
  cases s.object.own (key "x") <;> rfl

def conflict : Code Record (List Rejection) :=
  publish.bind fun _ => preflight.bind fun e => missing.bind fun r => .done [e,r]

theorem order :
    Trace publish fresh () lasting ∧
    Trace preflight lasting .syntax lasting ∧
    Trace missing lasting .reference lasting ∧
    Trace conflict fresh [.syntax,.reference] lasting := by
  obtain ⟨init,_,_,first,_,second,_⟩ := AnnexLocal.stopped
  have start : Trace publish fresh () lasting := store_trace.mpr (publish_eq.trans init)
  have reject : Trace preflight lasting .syntax lasting := by
    rw [Trace,trace_iff,preflight_eq,first];rfl
  have noX : Trace missing lasting .reference lasting := by
    rw [Trace,trace_iff,missing_eq,second];rfl
  exact ⟨start,reject,noX,then_iff.mpr ⟨_,start,bind_iff.mpr ⟨_,_,reject,
    bind_iff.mpr ⟨_,_,noX,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩

def hostScript (raw : Text) : Code Record (List Rejection) :=
  fetch (AnnexConflict.rescan (AnnexEval.concat [raw])) fun ts =>
    fetch (secondScript ts) fun
    | ((),[]) => conflict
    | _ => .blocked "trailing tokens"

theorem script_eq (raw : Text) :
    effect (hostScript raw) fresh =
      (AnnexConflict.textArgument secondScript [raw] >>= fun _ =>
        some ([Rejection.syntax,.reference],lasting)) := by
  rw [hostScript,Flow.Linear.lookup,AnnexConflict.textArgument]
  cases AnnexConflict.rescan (AnnexEval.concat [raw]) with
  | none => rfl
  | some ts =>
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.lookup]
    cases secondScript ts with
    | none => rfl
    | some out =>
      obtain ⟨⟨⟩,rest⟩ := out
      cases rest
      · exact trace_iff.mp order.2.2.2
      · rfl

theorem script_iff {raw : Text} {errors : List Rejection} {t : Record} :
    Trace (hostScript raw) fresh errors t ↔
      AnnexConflict.textArgument secondScript [raw] = some () ∧
      errors = [.syntax,.reference] ∧ t = lasting := by
  rw [Trace,trace_iff,script_eq]
  cases AnnexConflict.textArgument secondScript [raw] with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some a =>
    exact ⟨fun h => by cases h;exact ⟨rfl,rfl,rfl⟩,fun ⟨_,b,c⟩ => by cases b;cases c;rfl⟩

end JsProof.Test262.AnnexLocalComposition
