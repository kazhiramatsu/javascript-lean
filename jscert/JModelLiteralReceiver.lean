import JModelLiteralNames

/-!
Detached calls receive no explicit object. Direct parameter calls
retain the home object. A concise ordinary method rejects construction
through the missing construct operation rather than running its body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear
open GeneratorMeta (num key)

def initialReceiver (strict global : Bool) : Task Unit :=
  let setup := if global then anonymousFunction.bind fun _ =>
    saveAs "global" (AsyncActivation.bindThis globalId strict .absent)
    else Flow.Plan.done ()
  setup.bind fun _ => saveAs "thisValue" (.primitive .null)

theorem receiver_eq (strict global : Bool) :
    effect (initialReceiver strict global) initial = some ((),initialThis strict global) := by
  cases global <;> rfl

def detached (strict gen directive global : Bool) : Task Report :=
  (initialReceiver strict global).bind fun _ =>
  fresh.bind fun home => (install home (kind gen) "method" (strict || directive) 0 .capture).bind
    fun f => (saveAs "method" (.object f)).bind fun _ => (call f .absent [] gen).bind fun _ =>
    .read fun t => fetch (if global then read t "global" else some Objects.Value.undef)
      fun expected => fetch (read t "thisValue") fun v => record [.same v expected]

theorem detached_eq (strict gen directive global : Bool) :
    effect (detached strict gen directive global) initial =
      (capturedThis strict gen directive global).map packed := by
  rw [detached,sequence,receiver_eq,Option.bind_eq_bind,Option.bind_some,sequence,fresh,
    emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,install_eq,capturedThis]
  generalize (initialThis strict global).allocate LiteralMethod.fresh = pair
  obtain ⟨home,h⟩ := pair
  dsimp only
  cases once h home (kind gen) "method" (strict || directive) 0 .capture with
  | none => rfl
  | some pair =>
    obtain ⟨f,u⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,saveAs,emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,call_eq]
    cases LiteralMethod.call (save u "method" (.object f)) f .absent [] gen with
    | none => rfl
    | some pair =>
      obtain ⟨_,t⟩ := pair
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [effect,Flow.Linear.lookup]
      cases global with
      | false =>
        rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true)]
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.lookup]
        cases read t "thisValue" <;> rfl
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl]
        cases read t "global" with
        | none => rfl
        | some =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [Flow.Linear.lookup]
          cases read t "thisValue" <;> rfl

def parameterCall (strict useDefault : Bool) (v x : Values.Text) : Task Report :=
  let input := Objects.Value.primitive (.text v)
  let setup := if useDefault then saveAs "yield" input else Flow.Plan.done ()
  setup.bind fun _ => fresh.bind fun home =>
  (install home .ordinary "method" strict (if useDefault then 0 else 1)
    (.identity useDefault)).bind fun f =>
  (saveAs "obj" (.object home)).bind fun _ =>
  (call f (.explicit home) (if useDefault then [] else [input]) false).bind fun r =>
    record [.same r (.primitive (.text x))]

theorem parameter_eq (strict useDefault : Bool) (v x : Values.Text) :
    effect (parameterCall strict useDefault v x) initial =
      (parameter strict useDefault v x).map packed := by
  let input := Objects.Value.primitive (.text v)
  let setup := if useDefault then saveAs "yield" input else Flow.Plan.done ()
  have start : effect setup initial =
      some ((),if useDefault then save initial "yield" input else initial) := by
    cases useDefault <;> rfl
  rw [parameterCall]
  dsimp only
  rw [sequence,start,Option.bind_eq_bind,Option.bind_some,sequence,fresh,
    emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,install_eq,parameter]
  dsimp only
  generalize (if useDefault then save initial "yield" input else initial).allocate
    LiteralMethod.fresh = pair
  obtain ⟨home,h⟩ := pair
  dsimp only
  cases once h home .ordinary "method" strict (if useDefault then 0 else 1) (.identity useDefault) with
  | none => rfl
  | some pair =>
    obtain ⟨f,u⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,saveAs,emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,call_eq]
    cases LiteralMethod.call (save u "obj" (.object home)) f (.explicit home)
      (if useDefault then [] else [input]) false with
    | none => rfl
    | some pair => cases pair; rfl

def constructMethod (strict : Bool) : Task Report :=
  fresh.bind fun home => (install home .ordinary "method" strict 0 .empty).bind fun f =>
  (saveAs "obj" (.object home)).bind fun _ =>
  .read fun h => fetch (retrieve f h.extra.methods) fun _ => record [.throws .typeError]

theorem construct_eq (strict : Bool) :
    effect (constructMethod strict) initial = (LiteralMethod.constructMethod strict).map packed := by
  rw [constructMethod,sequence,fresh,emit_effect,Option.bind_eq_bind,Option.bind_some,
    sequence,install_eq,LiteralMethod.constructMethod]
  generalize initial.allocate LiteralMethod.fresh = pair
  obtain ⟨home,h⟩ := pair
  dsimp only
  cases once h home .ordinary "method" strict 0 .empty with
  | none => rfl
  | some pair =>
    obtain ⟨f,u⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,saveAs,emit_effect,Option.bind_eq_bind,Option.bind_some,effect,
      Flow.Linear.lookup,construct]
    cases retrieve f (save u "obj" (.object home)).extra.methods <;> rfl

end JsProof.JSCert.Registered.LiteralPlan
