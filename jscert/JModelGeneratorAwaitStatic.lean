import JModelGeneratorAwaitFrame

/-!
A class's outer binding is published after the static initializer.
The binding-only branch never calls its named expression. The reference
branch observes both captured values and the exact order of effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AwaitBinding
open Test262 GeneratorAwait Flow.Linear AsyncMachine
open GeneratorMeta (V key num str)
open LiteralMethod (initial read save)

abbrev Class := StaticArrow.Static LiteralMethod.Memory

def prepare : Task Class :=
  emit fun h => (StaticArrow.prepare h,(StaticArrow.prepare h).heap)

def publish (outer : Class) : Task Unit := emit fun h => ((),GeneratorAwait.complete outer h)

def namedExpression (star : Bool) : Task Unit :=
  prepare.bind fun outer =>
  (allocate (.ofStar star) "await" 1 true .empty).bind fun id =>
  .read fun h => fetch (LiteralMethod.value h id (key "name")) fun name =>
    fetch (LiteralMethod.value h id (key "length")) fun arity =>
    insist (decide (name = str "await")) <| insist (decide (arity = num 1)) <| publish outer

theorem named_eq (star : Bool) :
    effect (namedExpression star) initial = (binding star).map (Prod.mk ()) := by
  let f := named star
  change effect (fetch (LiteralMethod.value f.heap f.id (key "name")) fun n =>
    fetch (LiteralMethod.value f.heap f.id (key "length")) fun a =>
      insist (decide (n = str "await")) <| insist (decide (a = num 1)) <|
        publish (StaticArrow.prepare initial)) f.heap = _
  rw [binding,Flow.Linear.lookup]
  dsimp only
  cases LiteralMethod.value f.heap f.id (key "name") with
  | none => rfl
  | some n =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.lookup]
    cases LiteralMethod.value f.heap f.id (key "length") with
    | none => rfl
    | some a =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.test,Flow.Linear.test]
      cases decide (n = str "await") <;> cases decide (a = num 1) <;> rfl

theorem names {star : Bool} {t : Store} (run : Ends (namedExpression star) initial () t) :
    t = GeneratorAwait.complete (StaticArrow.prepare initial) (named star).heap ∧
    (named star).heap.extra.events = [] ∧ read (named star).heap "await" = none ∧
    read (named star).heap "C" = none ∧
    read t "C" = some (.object (StaticArrow.prepare initial).classInfo.ctor) := by
  have ok := runs_iff.mp (relation.mp run)
  obtain ⟨eq,events,free,hidden⟩ := untouched star
  rw [named_eq,eq] at ok
  cases ok
  exact ⟨rfl,events,free,hidden,LiteralMethod.saved ..⟩

def saveName (x : String) (v : V) : Task Unit := emit fun h => ((),save h x v)

def block (kind : Form) (v : V) : Task Unit :=
  (saveName "await" v).bind fun _ =>
  (saveName "fromParam" .undef).bind fun _ =>
  (saveName "fromBody" .undef).bind fun _ =>
  prepare.bind fun outer =>
  (allocate kind "" 0 true .reference).bind fun id =>
  (useFrame kind id).bind fun _ => publish outer

theorem block_eq (kind : Form) (v : V) :
    effect (block kind v) initial = (runBlock kind v).map (Prod.mk ()) := by
  let f := inBlock kind v
  change effect ((useFrame kind f.id).bind
    (fun _ => publish (StaticArrow.prepare (globals v)))) f.heap = _
  rw [sequence,called,runBlock]
  cases usingFrame f kind with
  | none => rfl
  | some pair => cases pair; rfl

def referenceCall (kind : Form) (v : V) : Task Seen :=
  (block kind v).bind fun _ => AsyncMachine.observe GeneratorAwait.observe

variable {kind : Form} {v : V} {out : Seen} {t : Store}

theorem static_call : Ends (referenceCall kind v) initial out t ↔
    runBlock kind v = some t ∧ GeneratorAwait.observe t = some out := by
  rw [referenceCall,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,_,ran,seen⟩
    obtain ⟨log,rfl⟩ := observe_iff.mp seen
    rw [relation,runs_iff,block_eq] at ran
    cases ok : runBlock kind v <;> rw [ok] at ran <;> cases ran
    exact ⟨rfl,log⟩
  · rintro ⟨ok,seen⟩
    exact ⟨(),t,relation.mpr (runs_iff.mpr (by rw [block_eq,ok]; rfl)),observe_iff.mpr ⟨seen,rfl⟩⟩

theorem reference_iff :
    (∃ t, Ends (referenceCall kind v) initial out t) ↔ reference kind v = some out := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨first,last⟩ := static_call.mp h
    exact GeneratorMeta.repack first last
  · intro ok
    obtain ⟨_,first,last⟩ := GeneratorMeta.unpack ok
    exact ⟨_,static_call.mpr ⟨first,last⟩⟩

theorem captures (h : Ends (referenceCall kind v) initial out t) :
    out = ⟨v,v,phases kind⟩ ∧ t.extra.events = phases kind ∧ read t "await" = some v ∧
      read t "C" = some (.object (StaticArrow.prepare (globals v)).classInfo.ctor) := by
  have eq := Option.some.inj ((reference_iff.mp ⟨t,h⟩).symm.trans (GeneratorAwait.order kind v))
  obtain ⟨run,observed⟩ := static_call.mp h
  obtain ⟨_,_,observed⟩ := GeneratorMeta.unpack observed
  obtain ⟨_,_,observed⟩ := GeneratorMeta.unpack observed
  obtain ⟨source,exported⟩ := outside kind v
  rw [run] at source exported
  cases observed
  exact ⟨eq,congrArg Seen.events eq,source,exported⟩

end JsProof.JSCert.Registered.AwaitBinding
