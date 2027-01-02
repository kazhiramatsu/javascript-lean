import JModelGeneratorInvocation
import FlowLexicalInitLookup
import Test262GeneratorCapture

/-!
Choose the environment saved at closure creation, then follow each
skipped record to its first named cell. A changed outer binding writes
back to the Script property. Strict immutable writes throw instead.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.CaptureCell
open Flow.Linear AsyncMachine Test262
open AsyncNamedScope (Environment Effect)
open LexicalInitComposition (resolve_eq assign_eq)

variable {S A : Type}

def read (env : Environment A) : Code S A :=
  (LexicalInitComposition.resolve env).bind fun v => fetch v Flow.Plan.done

theorem read_effect (env : Environment A) (s : S) :
    effect (read env) s = (AsyncNamedScope.get env).map (fun x => (x,s)) := by
  rw [read,sequence,resolve_eq]
  cases AsyncNamedScope.get env <;> rfl

open GeneratorMeta (V)
open GeneratorCapture.Names (World Origin store active load scope probe)

def select (site : Origin) : Code World (Environment V) :=
  .read fun h =>
  insist (active h site) <|
  fetch (load h) fun v => .done (scope (.object h.extra.fn) v site)

theorem selected (site : Origin) (s : World) :
    effect (select site) s = (GeneratorCapture.Names.resolve s site).map (fun env => (env,s)) := by
  rw [select,effect,GeneratorCapture.Names.resolve]
  cases active s site <;> cases load s <;> rfl

def lookup (site : Origin) : Code World V := (select site).bind read

theorem lookup_eq (site : Origin) (s : World) :
    effect (lookup site) s = (probe s site).map (fun v => (v,s)) := by
  rw [lookup,sequence,selected,probe]
  cases GeneratorCapture.Names.resolve s site with
  | none => rfl
  | some env => exact read_effect env s

def flush (result : Effect × Environment V) : Code World Effect :=
  match result.1 with
  | .changed =>
    (read result.2).bind fun v =>
    (AsyncMachine.modify fun h => store h v).bind fun _ => .done .changed
  | other => .done other

def assign (strict : Bool) (site : Origin) (rhs : V) : Code World Effect :=
  (select site).bind fun env =>
  (LexicalInitComposition.assign strict rhs env).bind flush

theorem assign_effect (strict : Bool) (site : Origin) (rhs : V) (s : World) :
    effect (assign strict site rhs) s = GeneratorCapture.Names.set strict s site rhs := by
  rw [assign,sequence,selected,GeneratorCapture.Names.set]
  cases GeneratorCapture.Names.resolve s site with
  | none => rfl
  | some env =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    rw [sequence,assign_eq]
    cases AsyncNamedScope.assign strict rhs env with
    | none => rfl
    | some pair =>
      obtain ⟨why,after⟩ := pair
      cases why with
      | ignored | typeError => rfl
      | changed =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind,flush]
        rw [sequence,read_effect]
        cases AsyncNamedScope.get after with
        | none => rfl
        | some v =>
          dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
          rw [sequence,AsyncMachine.modify,effect,Flow.Linear.lookup]
          cases store s v <;> rfl

end JsProof.JSCert.Registered.CaptureCell
