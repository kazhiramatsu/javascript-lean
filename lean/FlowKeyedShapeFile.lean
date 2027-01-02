import FlowKeyedShapeConstruction

/-!
Map and Set constructor observations, iterator aliases and descriptor
probes share an ordinary realm. Use the script's exact helper, including
when the script only accesses a method name or getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedShapeComposition
open Values Objects Flow.Linear KeyedShape
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Brand Initial)
open KeyedTableComposition (expect)
open ObjectBox (World)
open KeyedGate (Trace)
variable {s : Site} {h t : World} {p : Pair} {d : Datum} {q : Probe} {a b : Claim}
  {x : Brand} {args : Initial} {expected writes : Bool} {i : ObjectId} {k : Key}
  {prog : KeyedShape.Program} {use : Helper} {strict : Bool}


def program : KeyedShape.Program → Query.Op Unit
  | .metadata s k q => metadata s k q
  | .descriptor s a b w => descriptor s a b w
  | .returnThis s => returnThis s
  | .name s d => named s d
  | .aliasOf x m q => aliasOf x m q
  | .constructor x answer arg => positive x answer arg
  | .standard x answer arg => standard x answer arg
  | .direct x a b => direct x a b

theorem success_iff : Query.eval (program prog) = some () ↔ Success prog := by
  cases prog with
  | metadata => exact metadata_iff
  | descriptor => exact descriptor_iff
  | returnThis => exact return_iff
  | name => exact named_iff
  | aliasOf => exact alias_iff
  | constructor => exact positive_iff
  | standard =>
    rw [program,standard_eq,Success]
    exact ⟨standard_sound,standard_complete⟩
  | direct => exact direct_iff

theorem run_iff : run prog = some () ↔ Success prog := by
  refine ⟨run_sound,?_⟩
  cases prog with
  | metadata => exact metadata_complete
  | descriptor => exact descriptor_complete
  | returnThis => exact return_complete
  | name => exact named_complete
  | aliasOf => exact aliased_complete
  | constructor => exact positive_complete
  | standard => exact standard_complete
  | direct => exact direct_complete

theorem program_eq (p : KeyedShape.Program) : Query.eval (program p) = run p :=
  KeyedProbe.equal (success_iff.trans run_iff.symm)

def File (use : Helper) (p : KeyedShape.Program) :=
  p.helper = use ∧ Trace (program p) () () ()

theorem file_iff : File use prog ↔ Passed use prog := by
  rw [File,Trace,Query.trace,success_iff,Passed]

theorem check_iff : prog.accept use = true ↔ File use prog := by
  rw [file_iff]
  refine ⟨accept_sound,?_⟩
  rintro ⟨eq,ok⟩
  rw [Program.accept,run_iff.mpr ok,decide_eq_true eq];rfl

def Pass (use : Helper) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith KeyedShape.lexAll strict effective ts ∧
    KeyedShape.parse ts = some p ∧ File use p

theorem pass_iff {src : String} : Pass use strict src ↔ KeyedShape.Pass use strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} {ts : KeyedShape.Tokens} {p : KeyedShape.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedShape.lexAll body = .ok ts) (read : KeyedShape.parse ts = some p)
    (checked : p.accept use = true) (mode : Bool) : Pass use mode (script mode src) :=
  ⟨ts,p,lexedWith KeyedShape.lexAll bind comment lex mode,read,check_iff.mp checked⟩

end JsProof.Test262.KeyedShapeComposition
