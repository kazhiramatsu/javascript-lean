import JSourceDefaultCallSeries

/-!
Each stage is an independently parsed strict unary export. Index-based
local names will let multiple exports named run coexist. This linker
does not interpret imports or resolve filesystem paths.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipe
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

structure Package where
  text : String
  cmds : List Param.Command
  accepted : Param.accept text = some cmds

def read (src : String) : Option Package :=
  match h : Param.accept src with
  | none => none
  | some cmds => some ⟨src,cmds,h⟩

def parse : List String → Option (List Package)
  | [] => some []
  | src :: more => do
    let p ← read src
    let ps ← parse more
    pure (p :: ps)

theorem Package.moduleResult (p : Package) :
    Flow.ModuleResult p.text (Param.program p.cmds) [Param.contract (Param.form p.cmds)] :=
  (Param.contract_iff p.accepted _).mpr rfl

theorem read_iff (src : String) (p : Package) : read src = some p ↔ src = p.text := by
  cases p with
  | mk text cmds accepted =>
    constructor
    · unfold read
      split
      · intro bad
        cases bad
      · intro eq
        exact congrArg Package.text (Option.some.inj eq)
    · intro eq
      change src = text at eq
      subst src
      unfold read
      split
      · next no => rw [accepted] at no; cases no
      · next got =>
        have same := Option.some.inj (got.symm.trans accepted)
        subst cmds
        rfl

theorem parse_iff (texts : List String) (ps : List Package) :
    parse texts = some ps ↔ texts = ps.map Package.text := by
  constructor
  · induction texts generalizing ps with
    | nil =>
      intro eq
      cases eq
      rfl
    | cons text more ih =>
      rw [parse]
      cases item : read text with
      | none => intro bad; cases bad
      | some p =>
        cases tail : parse more with
        | none => intro bad; cases bad
        | some rest =>
          intro eq
          cases eq
          rw [(read_iff _ _).mp item,ih _ tail]
          rfl
  · rintro rfl
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons,parse,(read_iff p.text p).mpr rfl,ih]
      rfl

theorem source_binding {texts : List String} {ps : List Package} (parsed : parse texts = some ps) :
    texts = ps.map Package.text ∧
    ∀ p ∈ ps, Flow.ModuleResult p.text (Param.program p.cmds) [Param.contract (Param.form p.cmds)] :=
  ⟨(parse_iff _ _).mp parsed,fun p _ => p.moduleResult⟩

theorem rejects {texts : List String} {src : String} (member : src ∈ texts)
    (bad : Param.accept src = none) : parse texts = none := by
  cases got : parse texts with
  | none => rfl
  | some ps =>
    rw [(parse_iff _ _).mp got] at member
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp member
    rw [p.accepted] at bad
    cases bad

def Package.output (p : Package) (v : Flow.Val) := Param.result p.cmds [v]

def apply (ps : List Package) (v : Flow.Val) : Flow.Val :=
  ps.foldl (fun x p => p.output x) v

theorem apply_append (ps qs : List Package) (v : Flow.Val) :
    apply (ps ++ qs) v = apply qs (apply ps v) := by
  exact List.foldl_append

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.Package.moduleResult
#print axioms JsProof.JSCert.Source.Pipe.read_iff
#print axioms JsProof.JSCert.Source.Pipe.parse_iff
#print axioms JsProof.JSCert.Source.Pipe.source_binding
#print axioms JsProof.JSCert.Source.Pipe.rejects
#print axioms JsProof.JSCert.Source.Pipe.apply_append
