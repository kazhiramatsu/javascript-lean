import Test262DeleteScriptRead

/-!
Hoist ordinary, non-configurable Script declarations. Bare assignment
uses the same environment as the prior assignment profiles, permitting
a fresh configurable binding only in sloppy code.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteScript
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target ctx)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

def Statement.declaration : Statement → Option AssignmentVariable.Command
  | .declare x _ | .function x => some (.declare x none)
  | .callback => some (.declare "foo" none)
  | _ => none

def install (strict : Bool) (h : World) (name : String) : Option World := do
  let (fn,t) := ObjectBox.generated h .undef
  DeleteOrdinary.setVar strict t name fn

def setupFunctions (strict : Bool) (h : World) : List Statement → Option World
  | [] => some h
  | .function x::tail => do setupFunctions strict (← install strict h x) tail
  | _::tail => setupFunctions strict h tail

def Program.setup (strict : Bool) (p : Program) : Option World := do
  guard (p.code.all (Statement.legal strict))
  let h ← DeleteOrdinary.initial
  let t ← AssignmentVariable.prepare h (p.code.filterMap Statement.declaration)
  setupFunctions strict t p.code

def Prepared (strict : Bool) (p : Program) (t : World) : Prop :=
  p.code.all (Statement.legal strict) = true ∧ ∃ h u, DeleteOrdinary.initial = some h ∧
    AssignmentVariable.Instantiates h (p.code.filterMap Statement.declaration) u ∧
    setupFunctions strict u p.code = some t

theorem setup_iff {strict : Bool} {p : Program} {h : World} :
    p.setup strict = some h ↔ Prepared strict p h := by
  unfold Program.setup
  constructor
  · intro ok
    obtain ⟨_,legal,ok⟩ := unpack ok
    obtain ⟨_,initial,ok⟩ := unpack ok
    obtain ⟨_,declared,ok⟩ := unpack ok
    exact ⟨guarded legal,_,_,initial,AssignmentVariable.prepare_iff.mp declared,ok⟩
  · rintro ⟨legal,_,_,initial,declared,ok⟩
    rw [legal]
    exact repack (x := ()) rfl (repack initial (repack (AssignmentVariable.prepare_iff.mpr declared) ok))

/-- Only empty, parameterless user constructor bodies can be declared.
The .prototype data read is dynamic and may have been overwritten. -/
def construct (strict : Bool) (name : String) (h : World) : Option (V × World) := do
  if name == "Object" then return ← ObjectBox.applyObject h .construct .undef
  let (.normal (.object ctor),t) ← AssignmentVariable.read strict name h | none
  guard (ObjectBox.callable t ctor)
  let .object proto ← ObjectBox.read t ctor (key "prototype") | none
  let (obj,u) := t.allocate {prototype := some proto}
  return (.object obj,u)

/-- The single function expression supported by the reader writes a
global Boolean and falls through to an undefined result. -/
def call (strict : Bool) (h : World) : Option (V × World) := do
  let (.normal (.object ctor),t) ← AssignmentVariable.read strict "foo" h | none
  guard (ObjectBox.callable t ctor)
  let u ← DeleteOrdinary.setVar strict t "bIsFooCalled" (flag true)
  return (.undef,u)

theorem call_effect {strict : Bool} {h u : World} {v : V} (ok : call strict h = some (v,u)) :
    v = .undef ∧ ∃ ctor t, AssignmentVariable.read strict "foo" h =
      some (.normal (.object ctor),t) ∧ ObjectBox.callable t ctor = true ∧
      DeleteOrdinary.setVar strict t "bIsFooCalled" (flag true) = some u := by
  unfold call at ok
  obtain ⟨⟨status,t⟩,read,ok⟩ := unpack ok
  cases status <;> try cases ok
  rename_i raw
  cases raw <;> try cases ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨_,effect,done⟩ := unpack ok
  cases done
  exact ⟨rfl,_,t,read,guarded valid,effect⟩

theorem construct_prototype {strict : Bool} {h u : World} {id : ObjectId} {name : String}
    (user : (name == "Object") = false) (ok : construct strict name h = some (.object id,u)) :
    ∃ ctor t proto, AssignmentVariable.read strict name h = some (.normal (.object ctor),t) ∧
      ObjectBox.callable t ctor = true ∧ ObjectBox.read t ctor (key "prototype") =
      some (.object proto) ∧
      t.allocate {prototype := some proto} = (id,u) := by
  rw [construct,user] at ok
  obtain ⟨⟨status,t⟩,read,ok⟩ := unpack ok
  cases status <;> try cases ok
  rename_i raw
  cases raw <;> try cases ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨p,prototype,done⟩ := unpack ok
  cases p <;> cases done
  exact ⟨_,t,_,read,guarded valid,prototype,rfl⟩
end JsProof.Test262.DeleteScript
