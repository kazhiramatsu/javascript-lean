import FlowTypedArrayMember
import FlowTypedArrayBrandAllocate
import FlowTypedArrayConstructorArguments

/-! Optional receiver creation allocates a buffer and a view first.
For an instance property the lookup then walks the view, its concrete
prototype and the shared prototype with the original receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConstructorComposition
open TypedArrayConstructors
open TypedArrayBrands (Entry Store)
open ConstructorCheck (Code system Trace trace_iff expect expect_iff)
open Flow (Runs)
variable {p : TypedArrayConstructors.Program} {e : Entry} {n m : Nat}
  {member : TypedArrayConstructors.Member} {seed : Option Seed}
open Flow.Linear (machine require require_iff isolate)
open TypedArrayBrandComposition (typed typed_eq)
open Objects (Calls Heap)
variable {call : Calls Unit} {h t : Store}

def setup : Option Seed → Flow.Linear.Code Store Unit
  | none => .done ()
  | some x =>
      (typed x.element x.count).bind fun ref =>
        .read fun state => require (ref = .object viewId ∧
          Objects.TypedArrays.validate state.slots state.load ref = .normal x.record) (.done ())

theorem setup_runs (p : TypedArrayConstructors.Program) :
    Runs machine (setup p.binding) {} () p.initial := by
  unfold Program.initial
  cases p.binding with
  | none => exact .done
  | some x =>
    exact Runs.bind_iff.mpr ⟨_,_,Flow.Linear.runs_iff.mpr (typed_eq _ _ {}),
      .read (require_iff.mpr ⟨⟨rfl,fresh_valid _⟩,.done⟩)⟩

def locate (member : TypedArrayConstructors.Member) (seed : Option Seed) :
    Flow.Linear.Code Store Entry :=
  require (member.accepts seed = true) <|
    Flow.Linear.fetch (TypedArrayBrands.resolve (member.site seed) member.key.canonical)
      fun ref => .done ref

theorem locate_iff :
    Runs machine (locate member seed) h e t ↔ member.find seed = some e ∧ h = t := by
  rw [locate,member_iff,require_iff]
  cases TypedArrayBrands.resolve (member.site seed) member.key.canonical with
  | none =>
    exact ⟨fun ⟨_,ran⟩ => (by cases ran),fun ⟨⟨_,eq⟩,_⟩ => (by cases eq)⟩
  | some ref =>
    rw [Flow.Linear.fetch,Runs.done_iff,Option.some.injEq]
    exact and_assoc.symm

def inheritedRead (call : Calls Unit) (member : TypedArrayConstructors.Member)
    (e : Entry) : Option Seed → Flow.Linear.Code Store Unit
  | none => .done ()
  | some _ =>
    let key := member.key.property
    (isolate (chain key e) (TypedIntrinsic.read call viewId key 3)).bind fun result =>
      require (result.1 = .normal (.object e.id)) (.done ())

theorem inherited_runs (call : Calls Unit) :
    Runs machine (inheritedRead call member e seed) h () h := by
  cases seed with
  | none => exact .done
  | some x =>
    exact Runs.bind_iff.mpr ⟨(_,_),_,Flow.Linear.isolate_iff.mpr
      ⟨TypedIntrinsic.read_iff.mpr (inherited _ _ _),rfl⟩,require_iff.mpr ⟨rfl,.done⟩⟩

def target (call : Calls Unit) (p : TypedArrayConstructors.Program) :
    Flow.Linear.Code Store (Entry × Store) :=
  (setup p.binding).bind fun _ =>
    (locate p.constructed p.binding).bind fun ref =>
      (inheritedRead call p.constructed ref p.binding).bind fun _ =>
        .read fun state => .done (ref,state)

theorem target_iff :
    Runs machine (target call p) {} (e,h) t ↔
    p.constructed.find p.binding = some e ∧ Initial p.constructed e p.binding ∧
      h = p.initial ∧ t = p.initial := by
  rw [target,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,s,init,next⟩
    have eq := (init.deterministic (setup_runs p)).2
    subst s
    obtain ⟨_,_,read,last⟩ := Runs.bind_iff.mp next
    obtain ⟨found,rfl⟩ := locate_iff.mp read
    obtain ⟨⟨⟩,_,got,done⟩ := Runs.bind_iff.mp last
    have eq := (got.deterministic (inherited_runs call)).2
    cases Runs.read_iff.mp done
    exact ⟨found,initialized found,eq,eq⟩
  · rintro ⟨found,_,rfl,rfl⟩
    exact ⟨(),_,setup_runs p,Runs.bind (locate_iff.mpr ⟨found,rfl⟩)
      (Runs.bind (inherited_runs call) (.read .done))⟩

end JsProof.Test262.TypedArrayConstructorComposition
