import Test262IteratorPropsMutation

/-!
Two independent switches bind the requested edition and the presence
of propertyHelper.js. A proposal in one mode cannot pass another
mode. Every accepted Script is tied to its full lexical and parse input.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorProps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorShape (ordinary fromId functionProto)
open GeneratorMeta (Probe ascii)
open IntrinsicOwn (Part)

def Program.run : Program → Option Unit
  | .fromFn q => IteratorProps.fromFn q
  | .method draft field q => metadata draft field q
  | .callable draft expected => IteratorProps.callable draft expected
  | .identity xs => IteratorProps.identity xs
  | .inspect s claims => IteratorProps.inspect s claims
  | .write w => (Accessor.write w).map (fun _ => ())
  | .dispose d => Disposal.returned d
  | .calls c => Disposal.issued c

def Program.Completed : Program → Prop
  | .fromFn q => IteratorProps.fromFn q = some ()
  | .method draft field q => metadata draft field q = some ()
  | .callable draft expected => IteratorProps.callable draft expected = some ()
  | .identity xs => IteratorProps.identity xs = some ()
  | .inspect s claims => IteratorProps.inspect s claims = some ()
  | .write w => ∃ z, Accessor.write w = some z
  | .dispose d => Disposal.returned d = some ()
  | .calls c => Disposal.issued c = some ()

def Program.accept (draft helpers : Bool) (p : Program) :=
  decide (p.draft = draft ∧ p.property = helpers) && p.run.isSome

def Program.both := Program.accept false false
def Program.helpers := Program.accept false true
def Program.disposal := Program.accept true false
def Program.disposalHelpers := Program.accept true true

def Passed (draft helpers : Bool) (p : Program) :=
  (p.draft = draft ∧ p.property = helpers) ∧ p.Completed

variable {draft helpers : Bool} {p : Program}

theorem executed : p.run = some () ↔ p.Completed := by
  cases p with
  | write w =>
    constructor
    · intro ok
      change (Accessor.write w).map (fun _ => ()) = some () at ok
      obtain ⟨z,run,_⟩ := Assign.map_some ok
      exact ⟨z,run⟩
    · rintro ⟨z,run⟩
      rw [Program.run,run];rfl
  | _ => rfl

theorem accepted : p.accept draft helpers = true ↔ Passed draft helpers p := by
  rw [Program.accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨mode,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok;cases ok
    | some u => cases u;exact ⟨mode,executed.mp ran⟩
  · rintro ⟨mode,done⟩
    exact ⟨mode,by rw [executed.mpr done];rfl⟩

theorem exclusive {d h} (one : p.accept draft helpers = true) (two : p.accept d h = true) :
    draft = d ∧ helpers = h := by
  have a := (accepted.mp one).1
  have b := (accepted.mp two).1
  exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩

def Pass (draft helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed draft helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept draft helpers = true) (mode : Bool) : Pass draft helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accepted.mp checked⟩
end JsProof.Test262.IteratorProps
