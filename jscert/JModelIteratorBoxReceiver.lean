import JModelIteratorBoxInstall

/-!
Strict mode keeps the supplied callback receiver. Sloppy mode substitutes the global object for a nullish argument and allocates a fresh box for other primitives. The numeric callback converts that actual receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBoxing
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorBox.Driver (Actions driver)
open IteratorTrace (Cell Memory data)
open IteratorStream (iteratorKey)
open GeneratorMeta (V)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorBox (Literal initial Probe NumberTest actions numberProto numberEntries)
open IteratorBox.Driver (core context)
open IteratorFrom (cfg stringFn stringProto func)
open IteratorStream (Source)
open IteratorTrace (localValue setLocal)
open GeneratorMeta (key)

open IteratorStream (globalId finiteProto)

def boxed (v : V) : Code Memory V :=
  (.action (fun h => IteratorBox.box h v) "unsupported primitive box" :
    Code Memory (Objects.Completion ObjectId)).bind fun
      | .normal id => .done (.object id)
      | _ => .blocked "could not box the receiver"

theorem boxed_eq (v : V) (h : Memory) : effect (boxed v) h = (do
    let (.normal i,u) ← IteratorBox.box h v | none
    return (.object i,u)) := by
  rw [boxed,sequence,Flow.Linear.action]
  apply continue_eq
  rintro ⟨r,u⟩
  cases r <;> rfl

def receiver (strict : Bool) (v : V) : Code Memory V :=
  if strict then .done v else
    match v with
    | .object _ => .done v
    | .primitive .null | .primitive .undef => .done (.object globalId)
    | _ => boxed v

theorem receiver_eq (strict : Bool) (v : V) (h : Memory) :
    effect (receiver strict v) h = ArrayCallback.bindThis IteratorBox.box globalId strict h v := by
  cases strict with
  | true => rfl
  | false =>
    unfold receiver ArrayCallback.bindThis
    rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    cases v with
    | primitive d =>
      cases d <;> first | rfl | (dsimp only; rw [boxed_eq]; apply continue_eq; rintro ⟨r,t⟩; cases r <;> rfl)
    | symbol => dsimp only; rw [boxed_eq]; apply continue_eq; rintro ⟨r,t⟩; cases r <;> rfl
    | object => rfl

def methods : Flow.Coercion.Methods Cell Empty Empty where
  get id k := IteratorProperty.load (IteratorFrom.call {}) id k
  callable := IteratorBox.coercions.callable
  call fn self args := Flow.ObjectEffect.lift (fun h => IteratorBox.coercions.call h fn self args)

theorem models : Flow.Coercion.Models Flow.Linear.machine methods IteratorBox.coercions := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ _ => Flow.ObjectEffect.atomic _⟩
  intro id k h r t
  rw [Flow.Linear.runs_iff]
  change effect (IteratorProperty.load (IteratorFrom.call {}) id k) h = some (r,t) ↔ _
  rw [IteratorProperty.load_eq]
  rfl

def generate (strict : Bool) (self : V) : Code Memory (Objects.Completion V) :=
  (receiver strict self).bind fun actual =>
    (Flow.Coercion.run methods Symbols.Constant.toPrimitive.id (some .number) actual).bind fun
      | .normal (.primitive (.number x)) =>
        fetch (IteratorBox.shifted x) fun limit =>
        fetch (IteratorStream.loop true limit 24 (.ofNat 0)) fun xs => .read fun u =>
          let (v,z) := IteratorStream.create u finiteProto xs
          .write z (.done (.normal v))
      | _ => .blocked "expected a numeric receiver"

theorem generate_eq (strict : Bool) (self : V) (h : Memory) :
    effect (generate strict self) h = IteratorBox.generate strict h self := by
  rw [generate,sequence,receiver_eq,IteratorBox.generate]
  apply continue_eq
  rintro ⟨actual,t⟩
  rw [sequence,Flow.Linear.effect_of_implements (Flow.Coercion.run_iff models _ _ _)]
  apply continue_eq
  rintro ⟨r,u⟩
  cases r with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | number x =>
        dsimp only
        rw [Flow.Linear.lookup]
        apply continue_eq
        intro limit
        rw [Flow.Linear.lookup]
        rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem dispatched {mode : Bool} {m : Option IteratorBox.Mapper} {h : Memory} {self : V}
    (ok : (data ((core (actions mode m)).call numberEntries self [] h).2).invalid = false) :
    let out := (core (actions mode m)).call numberEntries self [] h
    Ends (generate mode self) h out.1 out.2 := by
  have hit := IteratorBox.Driver.entered (a:=actions mode m) (id:=numberEntries)
    (self:=self) (args:=[]) (h:=h) rfl ok
  exact Flow.Linear.trace_iff.mpr ((generate_eq _ _ _).trans hit)

end JsProof.JSCert.Registered.IteratorBoxing
