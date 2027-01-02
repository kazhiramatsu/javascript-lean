import JModelIteratorFromCollect

/-!
Literal construction allocates array and string objects before conversion. Conversion checks the expected exception while comparison additionally captures the array built by the VM.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.FromClient
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg hooks slot property fn onResult)
open Keyed.Constructor (nextKey valueKey doneKey)

def literal : IteratorFrom.Input → Code Memory V
  | .literal v => .done (.primitive v)
  | .freshSymbol => .read fun h => .done (.symbol (h.nodes.length + 20))
  | .string s => emit fun h => IteratorStream.create h IteratorFrom.stringProto [.text s]
  | .array xs =>
    fetch (Arrays.literal (some IteratorTrace.arrayProto) (xs.map fun d => some (.primitive d))) fun a =>
      emit fun h => let (i,t) := h.allocate a; (.object i,t)

theorem literal_eq (x : IteratorFrom.Input) (h : Memory) :
    effect (literal x) h = IteratorFrom.literal h x := by
  cases x with
  | array xs =>
    rw [literal,Flow.Linear.lookup,IteratorFrom.literal]
    apply continue_eq
    intro obj
    exact emit_effect _ _
  | _ => rfl

def conversion (x : IteratorFrom.Conversion) : Code Memory Unit :=
  (literal x.input).bind fun v =>
    (convert {} iterCtor v).bind fun r =>
      match r,x.fails with
      | .normal _,false | .typeError,true => .done ()
      | _,_ => .blocked "unexpected conversion result"

theorem conversion_eq (h : Memory) (x : IteratorFrom.Conversion) :
    store (conversion x) h = IteratorFrom.conversion h x := by
  rw [conversion,store_bind,literal_eq,IteratorFrom.conversion]
  apply continue_eq
  rintro ⟨v,t⟩
  rw [store_bind,convert_eq]
  apply continue_eq
  rintro ⟨r,z⟩
  cases r <;> cases x.fails <;> rfl

def comparison (x : IteratorFrom.Comparison) : Code Memory Unit :=
  (literal x.input).bind fun v => (make {} v).bind fun w => compare {} w x.values

theorem comparison_eq (h : Memory) (x : IteratorFrom.Comparison) :
    store (comparison x) h = IteratorFrom.comparison h x := by
  rw [comparison,store_bind,literal_eq,IteratorFrom.comparison]
  apply continue_eq
  rintro ⟨v,t⟩
  rw [store_bind,make_eq]
  apply continue_eq
  rintro ⟨w,z⟩
  exact compare_eq _ _ _ _

theorem compared {x : IteratorFrom.Comparison} {h z : Memory} (ran : Ends (comparison x) h () z) :
    ∃ v t w u r a i, Ends (literal x.input) h v t ∧
      Iteration.From.Obtained (hooks {}) cfg t v (.normal r,a) ∧
      Iteration.From.Exposed cfg a r (.normal w,u) ∧ Ends (arrayFrom {} w) u i z ∧
      IteratorStream.readArray z i = some (x.values.map Objects.Value.primitive) := by
  rw [relation,store_iff,comparison_eq] at ran
  obtain ⟨v,t,w,u,r,a,i,lit,got,placed,made,seen⟩ := IteratorFrom.compared_input ran
  refine ⟨v,t,w,u,r,a,i,?_,got,placed,array_iff.mpr made,seen⟩
  rw [relation,Flow.Linear.runs_iff,literal_eq]
  exact lit

def instantiate (g : Source) : Code Memory V :=
  fetch (IteratorStream.transient g) fun (xs,forever) =>
    emit fun h => IteratorStream.create h
      (if forever then IteratorStream.loopProto else IteratorStream.finiteProto) xs

theorem instantiate_eq (g : Source) (h : Memory) :
    effect (instantiate g) h = IteratorStream.instantiate h g := by
  rw [instantiate,Flow.Linear.lookup,IteratorStream.instantiate]
  apply continue_eq
  rintro ⟨xs,forever⟩
  exact emit_effect _ _

def simply (g : Source) (_self : V) : Code Memory Unit :=
  (instantiate g).bind fun v => (make {} v).bind fun _ => .done ()

theorem simply_eq (g : Source) (self : V) (h : Memory) :
    store (simply g self) h = IteratorFrom.simply h self g := by
  rw [simply,store_bind,instantiate_eq,IteratorFrom.simply]
  apply continue_eq
  rintro ⟨v,t⟩
  rw [store_bind,make_eq]
  rfl

def callableScript (g : Source) (d : Values.Datum) : Code Memory Unit :=
  (simply g (.object iterCtor)).bind fun _ => simply g (.primitive d)

theorem callable_eq (g : Source) (d : Values.Datum) :
    store (callableScript g d) initial = IteratorFrom.callableScript g d := by
  rw [callableScript,store_then,simply_eq,IteratorFrom.callableScript]
  apply continue_eq
  intro _
  exact simply_eq _ _ _

end JsProof.JSCert.Registered.FromClient
