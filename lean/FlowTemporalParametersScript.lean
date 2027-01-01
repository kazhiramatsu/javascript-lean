import FlowTemporalParametersSeries
import FlowTemporalBuiltinFile

/-!
Start with the actual global object and empty local table. Check header
obligations, execute the declaration pass, initialize the optional seed,
and feed its resulting environment into the row loop. The final
environment is observable although the original script existentially
quantifies it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


open TemporalAccessorComposition (precise precise_iff)

theorem exact_seed {atoms : List Atom} :
    atoms.all (fun a => precise a.input) = true ↔ ∀ a, a ∈ atoms → a.input.Exact := by
  induction atoms with
  | nil => exact ⟨(fun _ _ m => nomatch m),fun _ => rfl⟩
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true,precise_iff,ih]
    constructor
    · rintro ⟨first,tail⟩ x m
      cases m with
      | head => exact first
      | tail _ more => exact tail _ more
    · intro all
      exact ⟨all _ List.mem_cons_self,fun _ m => all _ (List.mem_cons_of_mem _ m)⟩

def program (strict : Bool) (r : Realm) (p : TemporalParameters.Program)
    (global : Object) : Code S Env :=
  seq (ensure (TemporalNewRequired.target p.family).admitted) <|
    seq (ensure (!p.rows.isEmpty)) <|
    seq (ensure (p.seed.items.all (fun a => precise a.input))) <|
    (declare (.script strict) false ⟨global,[]⟩ p.keys).bind fun e =>
      (prepare (.script strict) r e p.seed).bind fun b =>
        rows strict r p.helper p.seed b p.rows

structure Finished (strict : Bool) (r : Realm) (p : TemporalParameters.Program) (global : Object)
    (w : World S) (c : Env) (t : World S) : Prop where
  registered : (TemporalNewRequired.target p.family).Listed
  nonempty : !p.rows.isEmpty = true
  exactSeed : ∀ a, a ∈ p.seed.items → a.input.Exact
  steps : ∃ e b u, TemporalRelations.Declare (.script strict) false ⟨global,[]⟩ p.keys e ∧
    Prepared (.script strict) r p.seed (keys p.rows) e w b u ∧
    RanAll strict r p.helper p.seed b u p.rows c t

theorem finished_iff :
    Runs sys (program strict r p global) w c t ↔ Finished strict r p global w c t := by
  rw [program,test_step,test_step,test_step,exact_seed,inspected_step declare_iff]
  constructor
  · rintro ⟨listed,someRows,exact,e,start,rest⟩
    obtain ⟨b,u,init,ran⟩ := Runs.bind_iff.mp rest
    have names : Pending false e (p.seed.keys ++ keys p.rows) := (pending start).1
    exact ⟨TemporalBuiltin.listed listed,someRows,exact,e,b,u,start,
      (setup_iff names).mp init,rows_iff.mp ran⟩
  · intro ok
    obtain ⟨e,b,u,start,init,ran⟩ := ok.steps
    exact ⟨TemporalBuiltinComposition.allowed ok.registered,ok.nonempty,ok.exactSeed,e,start,
      Runs.bind_iff.mpr ⟨b,u,prepare_iff.mpr init.setup,rows_iff.mpr ran⟩⟩

theorem final_frame (done : Finished strict r p global w c t) :
    c.target = global ∧ Ready c t p.seed ∧ w.extendsHeap t := by
  obtain ⟨e,b,u,start,init,ran⟩ := done.steps
  obtain ⟨target,prior,ext,_⟩ := frame ran
  exact ⟨target.trans (init.global.trans (declare_target start)),
    init.inputs.later prior ext,World.append init.frame ext⟩

theorem executed_iff :
    (∃ c, Trace (program strict r p global) w c t) ↔ Executed strict r p global w t := by
  constructor
  · rintro ⟨c,run⟩
    have done := finished_iff.mp (TemporalWorld.trace_iff.mp run)
    obtain ⟨target,ready,ext⟩ := final_frame done
    obtain ⟨e,b,u,start,init,ran⟩ := done.steps
    exact ⟨done.registered,done.nonempty,done.exactSeed,
      ⟨e,b,c,u,start,init,ran,target,ready⟩,ext⟩
  · intro ok
    obtain ⟨e,b,c,u,start,init,ran,_⟩ := ok.program
    exact ⟨c,TemporalWorld.trace_iff.mpr (finished_iff.mpr
      ⟨ok.registered,ok.nonempty,ok.exactSeed,e,b,u,start,init,ran⟩)⟩

end JsProof.Test262.TemporalParametersComposition
