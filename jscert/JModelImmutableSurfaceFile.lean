import JModelImmutableSurfaceMethod

/-!
The helper's negative constructor probe and the actual new expression
are distinct. Construction checks the created block and inherited
method, records the raised error, and retains its final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableSurfaceFile
open Test262 Objects Objects.Buffers Objects.Buffers.Lock
open Test262.BufferSurface
open BufferBrand (proto callee initial)
open GeneratorMeta (Store V key num poisonCall writeCheck deleteCheck)
open AsyncMachine (Ends)
open ImmutableMachine (ask put query update action)
open Flow.Linear (Code)
open ImmutableSurfaceProbe ImmutableSurfaceMethod
variable {m : Method} {n : Nat} {t : Store} {p : BufferSurface.Program} {strict : Bool}

def Construct (m : Method) (n : Nat) (t : Store) :=
  m ≠ .getter ∧
  Ends (read proto (key m.name) 1) (initial m .ctor).heap
    (.normal (.object callee)) (initial m .ctor).heap ∧
  Constructors.HelperReturns (.method (entry m)) false ∧
  Constructors.Probe.negated.asserted false ∧
  (∃ block u, Ends (ask fun req => Build.create Build.bounded req) (request n)
    (.ok block,u) (request n) ∧ block.slots = .array n none) ∧
  Ends (read (fresh m).1 (key m.name) 2) (fresh m).2.heap
    (.normal (.object callee)) (fresh m).2.heap ∧
  ¬ Constructors.Constructible (.method (entry m)) ∧
  ∃ e, Ends (ask fun h => GeneratorMeta.World.constructError h callee) (fresh m).2 e
    (fresh m).2 ∧ e.reason = .nonConstructor callee ∧ e.final.heap = t

theorem construct_iff : Construct m n t ↔ BufferSurface.Rejected m n t := by
  constructor
  · rintro ⟨method,property,check,neg,⟨block,u,create,size⟩,inheritance,bad,e,raised,reason,heap⟩
    exact ⟨method,read_iff.mp property,check,neg,
      ⟨block,u,Build.create_iff.mp (query.mp create).1,size⟩,
      read_iff.mp inheritance,bad,e,(query.mp raised).1,reason,heap⟩
  · intro r
    obtain ⟨block,u,built,size⟩ := r.created
    obtain ⟨e,raised,reason,heap⟩ := r.caught
    exact ⟨r.method,read_iff.mpr r.property,r.checked,r.negated,
      ⟨block,u,query.mpr ⟨Build.create_iff.mpr built,rfl⟩,size⟩,
      read_iff.mpr r.inherited,r.invalid,e,query.mpr ⟨raised,rfl⟩,reason,heap⟩

def Evidence (p : BufferSurface.Program) (t : Store) : Prop :=
  match p with
  | .getter name arity => Accessor name arity t
  | .method m name arity => m ≠ .getter ∧ Callable m name arity t
  | .construct m size => Construct m size t

theorem evidence_iff : Evidence p t ↔ BufferSurface.Runs strict p t := by
  cases p with
  | getter => exact ImmutableSurfaceMethod.accessor_iff
  | method => exact and_congr Iff.rfl method_iff
  | construct => exact construct_iff

theorem file {W Q R : Type} (sys : Flow.System W Q R) (w : W) {helper : Bool} {src : String} :
    BufferSurface.Verified helper strict src ↔ Accepted sys w BufferSurface.lex BufferSurface.parse
      strict src (fun p => p.helper = helper ∧ ∃ t, Evidence p t) :=
  ImmutableMachine.source (run := BufferSurface.Runs strict)
    (pick := BufferSurface.Program.helper) evidence_iff

end JsProof.JSCert.Registered.ImmutableSurfaceFile
