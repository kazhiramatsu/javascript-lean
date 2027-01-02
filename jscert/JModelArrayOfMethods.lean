import JModelArrayOfConstruct

/-!
ArrayCreate and the ordinary/array definition plans are shared with
Array.from. The throwing proxy branch checks its live handler, installs
the newly materialized descriptor and then raises a fresh object.
The length assignment is a separate action.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayOfVM
open Objects Test262
open ArrayOf (State Memory Builder ops)
open Flow.Linear (Code fetch insist effect lookup_eq)
open IteratorBuild.Id (arrayProto root)
open Flow.FromPlan (arrayDefine arrayLength ordinaryDefine ordinaryLength arrayTarget)

def proxy (i k : Nat) (x : V) : Code Memory (Objects.Completion Unit) :=
  .read fun h => fetch h.extra.proxy fun p =>
    insist (decide (i = p.proxy ∧ p.target ≠ p.proxy) && ArrayOf.looked h p.handler) <|
      .write (ArrayOf.afterDescriptor h (.full (.fresh x))) <| .read fun u =>
        let (status,t) := ArrayOf.thrown (α := Unit) (.index k) u
        .write t (.done status)

theorem proxy_effect (i k x h) : effect (proxy i k x) h = ArrayOf.proxyDefine h i k x := by
  rw [proxy,effect,ArrayOf.proxyDefine]
  apply lookup_eq
  intro p
  rw [Flow.Linear.test]
  exact Flow.Linear.continue_eq fun _ => rfl

def methods (b : Builder) : Methods State where
  constructor := ArrayOf.isConstructor
  construct := construct b
  create n := arrayTarget arrayProto (some n)
  define := if b.isArray then arrayDefine else if b = .throwIndex then proxy else ordinaryDefine
  finish := if b.isArray then arrayLength else if b = .throwIndex then
    fun _ _ => .blocked "unexpected proxy length assignment" else ordinaryLength ArrayOf.hooks

theorem models (b : Builder) : Models (methods b) (ops b) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => construct_effect ..,
    fun _ _ => Flow.FromPlan.array_target ..,?_,?_⟩
  · intro h i k x
    dsimp only [methods,ops]
    cases b.isArray with
    | true => exact Flow.FromPlan.array_define ..
    | false =>
      by_cases trigger : b = .throwIndex
      · rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,
          ite_eq_left trigger,ite_eq_left trigger]
        exact proxy_effect ..
      · rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,
          ite_eq_right trigger,ite_eq_right trigger]
        exact Flow.FromPlan.ordinary_define ..
  · intro h i k
    dsimp only [methods,ops]
    cases b.isArray with
    | true => exact Flow.FromPlan.array_length ..
    | false =>
      by_cases trigger : b = .throwIndex
      · rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,
          ite_eq_left trigger,ite_eq_left trigger]
        rfl
      · rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,
          ite_eq_right trigger,ite_eq_right trigger]
        exact Flow.FromPlan.ordinary_length ..

theorem trapped {i k x e h t}
    (ok : Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start ((methods .throwIndex).define i k x) h)
      (Flow.VM.start (.done (.throwValue e)) t)) :
    ∃ p desc u, h.extra.proxy = some p ∧ i = p.proxy ∧
      (∀ call, Get call h p.handler (GeneratorMeta.key "defineProperty") (.object p.handler)
        h.nodes.length (.normal (.object ArrayOf.trapId),h)) ∧
      IntrinsicOwn.fromDescriptor h root (some (.fresh x)) = (.normal (.object desc),u) ∧
      h.node desc = none ∧
      ArrayOf.thrown (α := Unit) (.index k) u = (.throwValue e,t) ∧
      Integrity.Proxy.define (ArrayOf.trap k p) h i (Assign.indexKey k) (.full (.fresh x)) =
        some (.throwValue e,t) := by
  have stored := Flow.Linear.trace_iff.mp ok
  rw [(models .throwIndex).define] at stored
  exact ArrayOf.trap_effects stored

end JsProof.JSCert.Registered.ArrayOfVM
